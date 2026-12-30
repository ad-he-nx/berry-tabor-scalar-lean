module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Bounded differences for finite products

The moment-generating-function proof uses the one-dimensional Hoeffding lemma
from Mathlib. Each induction step exposes one coordinate and averages it out.
All coordinates may have different laws. This proof uses neither a Gaussian
limit theorem nor approximate independence.
-/

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace BerryTabor

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Centering a measurable variable of diameter at most b gives variance proxy
b²/4, using the infimum of its range as the left endpoint in Hoeffding's lemma. -/
theorem subgaussian_of_diameter {f : A → ℝ} {b : ℝ≥0}
    (hf : Measurable f) (hd : ∀ x y, |f x - f y| ≤ (b : ℝ)) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂μ) ((b / 2)^2) μ := by
  let a := sInf (Set.range f)
  have hlo (x : A) : f x - ↑b ∈ lowerBounds (Set.range f) := by
    rintro _ ⟨y, rfl⟩
    linarith only [(abs_le.mp (hd x y)).2]
  have hI : ∀ᵐ x ∂μ, f x ∈ Set.Icc a (a + ↑b) := by
    refine ae_of_all _ fun x => ⟨csInf_le ⟨_, hlo x⟩ (Set.mem_range_self x), ?_⟩
    have h : f x - ↑b ≤ a := le_csInf ⟨_, Set.mem_range_self x⟩ (hlo x)
    exact sub_le_iff_le_add.mp h
  have he : ‖a + (b : ℝ) - a‖₊ = b := by
    rw [add_sub_cancel_left, Real.nnnorm_of_nonneg b.coe_nonneg]
    rfl
  rw [← he] -- the right endpoint difference is exactly b
  exact hasSubgaussianMGF_of_mem_Icc hf.aemeasurable hI

private theorem abs_integral_le_bound {f : A → ℝ} {M : ℝ}
    (h : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M := by
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := ae_of_all _ fun x => by simpa using h x
  simpa using norm_integral_le_of_norm_le_const hb

private theorem integrable_of_abs_bound {f : A → ℝ} {M : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_mem_Icc (-M) M hf.aemeasurable (ae_of_all _ fun x => abs_le.mp (hb x))

/-- One step of the induction. First center in the first coordinate, then
bound the fluctuations of the resulting conditional mean. -/
theorem subgaussian_prod_step {f : A × B → ℝ} {M : ℝ} {b c : ℝ≥0}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (hd : ∀ y x x', |f (x, y) - f (x', y)| ≤ (b : ℝ))
    (hrest : HasSubgaussianMGF
      (fun y => (∫ x, f (x, y) ∂μ) - ∫ u, ∫ x, f (x, u) ∂μ ∂ν) c ν) :
    HasSubgaussianMGF (fun z => f z - ∫ w, f w ∂μ.prod ν) ((b / 2)^2 + c) (μ.prod ν) := by
  let g (y : B) := ∫ x, f (x, y) ∂μ
  let m := ∫ y, g y ∂ν
  let v : ℝ≥0 := (b / 2)^2
  have havg : (∫ w, f w ∂μ.prod ν) = m :=
    integral_prod_symm f (integrable_of_abs_bound hf hb)
  have hslice (y : B) : HasSubgaussianMGF (fun x => f (x, y) - g y) v μ :=
    subgaussian_of_diameter (hf.comp (measurable_id.prodMk measurable_const)) (hd y)
  have hi (t : ℝ) : Integrable (fun z => exp (t * (f z - m))) (μ.prod ν) := by
    apply integrable_exp_mul_of_mem_Icc (a := -M - m) (b := M - m)
      (hf.aemeasurable.sub_const m)
    exact ae_of_all _ fun z => ⟨sub_le_sub (abs_le.mp (hb z)).1 le_rfl,
      sub_le_sub (abs_le.mp (hb z)).2 le_rfl⟩
  rw [havg]
  refine ⟨hi, fun t => ?_⟩
  rw [mgf, integral_prod_symm _ (hi t)]
  calc
    _ ≤ ∫ y, exp (↑v * t^2 / 2) * exp (t * (g y - m)) ∂ν := by
      refine integral_mono (hi t).integral_prod_right
        ((hrest.integrable_exp_mul t).const_mul _) fun y => ?_
      calc
        _ = mgf (fun x => f (x, y) - g y) μ t * exp (t * (g y - m)) := by
          rw [mgf, ← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hslice y).mgf_le t) (exp_pos _).le
    _ = exp (↑v * t^2 / 2) * mgf (fun y => g y - m) ν t := integral_const_mul _ _
    _ ≤ exp (↑v * t^2 / 2) * exp (↑c * t^2 / 2) :=
      mul_le_mul_of_nonneg_left (hrest.mgf_le t) (exp_pos _).le
    _ = exp (↑(v + c) * t^2 / 2) := by rw [← Real.exp_add, NNReal.coe_add]; congr 1; ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem subgaussian_via_equiv {e : A ≃ᵐ B} (he : MeasurePreserving e μ ν)
    {f : A → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun z => f (e.symm z) - ∫ w, f (e.symm w) ∂ν) c ν) :
    HasSubgaussianMGF (fun z => f z - ∫ w, f w ∂μ) c μ := by
  rw [he.symm.integral_comp' f] at h
  have hh : HasSubgaussianMGF (fun z => f (e.symm z) - ∫ w, f w ∂μ) c (μ.map e) := by
    rw [he.map_eq]
    exact h
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using
    HasSubgaussianMGF.of_map he.measurable.aemeasurable hh

/-- Coordinatewise oscillation bounds. They need only hold for two input
configurations that agree off a single coordinate. -/
def BoundedDifferences {ι : Type*} {U : ι → Type*}
    (f : (∀ i, U i) → ℝ) (b : ι → ℝ≥0) : Prop :=
  ∀ (i : ι) (x y : ∀ i, U i), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ (b i : ℝ)

/-- Integrating one coordinate preserves the other coordinate bounds. -/
theorem BoundedDifferences.integrate_nth {n : ℕ} {U : Fin (n+1) → Type*}
    [∀ i, MeasurableSpace (U i)] {f : (∀ i, U i) → ℝ}
    {b : Fin (n+1) → ℝ≥0} {M : ℝ} (hd : BoundedDifferences f b)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (k : Fin (n+1)) (ν : Measure (U k)) [IsProbabilityMeasure ν] :
    BoundedDifferences (fun y : ∀ j, U (k.succAbove j) =>
      ∫ x, f ((MeasurableEquiv.piFinSuccAbove U k).symm (x, y)) ∂ν)
      (fun i => b (k.succAbove i)) := by
  let e := MeasurableEquiv.piFinSuccAbove U k
  have hi (y : ∀ j, U (k.succAbove j)) : Integrable (fun x => f (e.symm (x, y))) ν :=
    integrable_of_abs_bound
      ((hf.comp e.symm.measurable).comp (measurable_id.prodMk measurable_const))
      (fun x => hb _)
  intro i y z hyz
  rw [← integral_sub (hi y) (hi z)]
  refine abs_integral_le_bound fun x => hd (k.succAbove i) _ _ ?_
  rw [k.forall_iff_succAbove]
  constructor
  · intro _
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_apply_same]
  · intro j hj
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove]
    exact hyz j (fun h => hj (congrArg k.succAbove h))

private theorem subgaussian_fin_pi_of_boundedDifferences {n : ℕ}
    {U : Fin n → Type*} [∀ i, MeasurableSpace (U i)]
    (laws : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (laws i)]
    {f : (∀ i, U i) → ℝ} {b : Fin n → ℝ≥0} {M : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hd : BoundedDifferences f b) :
    HasSubgaussianMGF (fun z => f z - ∫ w, f w ∂Measure.pi laws)
      (∑ i, (b i / 2)^2) (Measure.pi laws) := by
  induction n with
  | zero =>
    let z : ∀ i, U i := fun i => Fin.elim0 i
    have hc : f = fun _ => f z := funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [hc]
    simp
  | succ n ih =>
    let k : Fin (n+1) := 0
    let e := MeasurableEquiv.piFinSuccAbove U k
    apply subgaussian_via_equiv (measurePreserving_piFinSuccAbove laws k)
    rw [Fin.sum_univ_succAbove _ k]
    have hm : Measurable (fun z => f (e.symm z)) := hf.comp e.symm.measurable
    refine subgaussian_prod_step hm (fun z => hb _) ?_ ?_
    · intro y x x'
      refine hd k _ _ ?_
      rw [k.forall_iff_succAbove]
      refine ⟨fun h => (h rfl).elim, fun j _ => ?_⟩
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove]
    · exact ih (fun i => laws (k.succAbove i))
        hm.stronglyMeasurable.integral_prod_left'.measurable
        (fun y => abs_integral_le_bound (fun x => hb _))
        (hd.integrate_nth hf hb k (laws k))

/-- The sub-Gaussian form of McDiarmid's inequality for arbitrary finite
products of probability measures, allowing different coordinate spaces. -/
theorem subgaussian_pi_of_boundedDifferences {ι : Type*} [Fintype ι]
    {U : ι → Type*} [∀ i, MeasurableSpace (U i)]
    (laws : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (laws i)]
    {f : (∀ i, U i) → ℝ} {b : ι → ℝ≥0} {M : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hd : BoundedDifferences f b) :
    HasSubgaussianMGF (fun z => f z - ∫ w, f w ∂Measure.pi laws)
      (∑ i, (b i / 2)^2) (Measure.pi laws) := by
  let e := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft U e
  apply subgaussian_via_equiv (measurePreserving_piCongrLeft laws e).symm
  rw [← e.sum_comp (fun i => (b i / 2)^2)]
  refine subgaussian_fin_pi_of_boundedDifferences (fun i => laws (e i))
    (hf.comp E.measurable) (fun z => hb _) (b := fun i => b (e i)) ?_
  intro i x y hxy
  refine hd (e i) _ _ ?_
  intro j hj
  obtain ⟨k, rfl⟩ := e.surjective j
  change E x (e k) = E y (e k)
  simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact hxy k (fun h => hj (congrArg e h))

/-- The same estimate for independent measurable inputs on an arbitrary
probability space, using the pushforward law of the whole vector. -/
theorem subgaussian_of_indep_boundedDifferences {n : ℕ} {X : Fin n → A → B}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {f : (Fin n → B) → ℝ} {b : Fin n → ℝ≥0} {M : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hd : BoundedDifferences f b) :
    HasSubgaussianMGF (fun z => f (fun i => X i z) - ∫ w, f (fun i => X i w) ∂μ)
      (∑ i, (b i / 2)^2) μ := by
  have hm : Measurable (fun z i => X i z) := Measurable.of_eval hX
  have h := subgaussian_pi_of_boundedDifferences (fun i => μ.map (X i)) hf hb hd
  rw [← hind.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)] at h
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable] at h
  exact HasSubgaussianMGF.of_map hm.aemeasurable h

/-- Two-sided sub-Gaussian tail using an upper bound on the variance proxy.
An application may use a uniform bound even when the proxy vanishes. -/
theorem measure_abs_ge_of_subgaussian {X : A → ℝ} {v : ℝ≥0} {V t : ℝ}
    (h : HasSubgaussianMGF X v μ) (hv : (v : ℝ) ≤ V) (ht : 0 ≤ t) :
    μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * exp (-t^2 / (2 * V))) := by
  let V' : ℝ≥0 := ⟨V, v.coe_nonneg.trans hv⟩
  have h' : HasSubgaussianMGF X V' μ := by
    refine ⟨h.integrable_exp_mul, fun u => (h.mgf_le u).trans (exp_le_exp.mpr ?_)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg u)) (by norm_num)
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := by
    intro ω hω
    simpa only [Set.mem_ofPred_eq, Set.mem_union, abs_eq_max_neg, le_max_iff, Pi.neg_apply] using hω
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← measureReal_def, two_mul]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (h'.measure_ge_le ht) (h'.neg.measure_ge_le ht)))

private theorem variance_proxy_bound {ι : Type*} [Fintype ι] {b : ι → ℝ≥0} {V : ℝ}
    (hv : (∑ i, (b i : ℝ)^2) ≤ V) :
    ((∑ i, (b i / 2)^2 : ℝ≥0) : ℝ) ≤ V / 4 := by
  simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, div_pow]
  rw [← Finset.sum_div]
  norm_num
  exact div_le_div_of_nonneg_right hv (by norm_num)

/-- McDiarmid's two-sided inequality for a finite product, with V any upper
bound on the sum of squared bounded differences. -/
theorem mcdiarmid_pi {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, MeasurableSpace (U i)]
    (laws : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (laws i)]
    {f : (∀ i, U i) → ℝ} {b : ι → ℝ≥0} {M V t : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hd : BoundedDifferences f b)
    (hv : (∑ i, (b i : ℝ)^2) ≤ V) (ht : 0 ≤ t) :
    Measure.pi laws {z | t ≤ |f z - ∫ w, f w ∂Measure.pi laws|} ≤
      ENNReal.ofReal (2 * exp (-2 * t^2 / V)) := by
  have h := subgaussian_pi_of_boundedDifferences laws hf hb hd
  rw [show -2 * t^2 / V = -t^2 / (2 * (V / 4)) by ring]
  exact measure_abs_ge_of_subgaussian h (variance_proxy_bound hv) ht

/-- McDiarmid's two-sided inequality for independent inputs. -/
theorem mcdiarmid_of_indep {n : ℕ} {X : Fin n → A → B}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {f : (Fin n → B) → ℝ} {b : Fin n → ℝ≥0} {M V t : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hd : BoundedDifferences f b)
    (hv : (∑ i, (b i : ℝ)^2) ≤ V) (ht : 0 ≤ t) :
    μ {z | t ≤ |f (fun i => X i z) - ∫ w, f (fun i => X i w) ∂μ|} ≤
      ENNReal.ofReal (2 * exp (-2 * t^2 / V)) := by
  have h := subgaussian_of_indep_boundedDifferences hX hind hf hb hd
  rw [show -2 * t^2 / V = -t^2 / (2 * (V / 4)) by ring]
  exact measure_abs_ge_of_subgaussian h (variance_proxy_bound hv) ht

end BerryTabor
