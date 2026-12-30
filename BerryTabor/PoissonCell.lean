module

public import BerryTabor.Counting
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section


/-!
# The unit Poisson process on one cell

A cell draws N with the Poisson law of mean one and keeps the first N
independent uniform positions, independently of N.
-/
noncomputable section
namespace BerryTabor.Poisson
open MeasureTheory ProbabilityTheory Set Filter Topology

lemma integral_independent {I X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : I → X → ℝ) (hf : ∀ i, Measurable (f i)) (s : Finset I) :
    (∫ ω, ∏ i ∈ s, f i (ω i) ∂Measure.infinitePi (fun _ : I => μ)) =
      ∏ i ∈ s, ∫ x, f i x ∂μ := by
  let P := Measure.infinitePi (fun _ : I => μ)
  let Y := fun (i : I) (ω : I → X) => f i (ω i)
  have hi : iIndepFun Y P := iIndepFun_infinitePi (X := f) hf
  have hm (i : I) : Measurable (Y i) := (hf i).comp (measurable_pi_apply i)
  have he (i : I) : (∫ ω, Y i ω ∂P) = ∫ x, f i x ∂μ := by
    have hh := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
      (hf i).aestronglyMeasurable
    rw [show P = _ from rfl, Measure.infinitePi_map_eval] at hh
    exact hh.symm
  have h := (hi.restrict s).integral_fun_prod_eq_prod_integral
    (fun i => (hm i.val).aestronglyMeasurable)
  simp only [Finset.restrict, he] at h
  simp_rw [← Finset.prod_coe_sort s]
  exact h

def uniform : Measure unitInterval := volume.comap (Subtype.val : unitInterval → ℝ)

lemma uniform_map : uniform.map Subtype.val = volume.restrict (Icc (0:ℝ) 1) := by
  rw [uniform, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap]
  simp
  rfl

instance : IsProbabilityMeasure uniform := by
  apply (Measure.isProbabilityMeasure_map_iff (f := Subtype.val)
    measurable_subtype_coe.aemeasurable).mp
  rw [uniform_map]
  exact ⟨by simp [Real.volume_Icc]⟩

abbrev Cell := ℕ × (ℕ → unitInterval)
def cellLaw := (poissonMeasure 1).prod (Measure.infinitePi (fun _ : ℕ => uniform))
instance : IsProbabilityMeasure cellLaw := by unfold cellLaw; infer_instance

def value (p : Test) (k : ℤ) (c : Cell) :=
  ∏ i ∈ Finset.range c.1, p.factor ((c.2 i : ℝ) + k)

lemma value_cont (p : Test) (k : ℤ) : Continuous (value p k) :=
  continuous_prod_of_discrete_left.mpr fun n => by
    simp only [value]
    apply continuous_finsetProd
    intro i _
    apply p.factor_cont.comp
    fun_prop

lemma value_unit (p : Test) (k : ℤ) (c : Cell) : value p k c ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (p.factor_mem _).1),
   Finset.prod_le_one₀ (fun _ _ => (p.factor_mem _).1) (fun _ _ => (p.factor_mem _).2)⟩

lemma poisson_gen (x : ℝ) : (∫ n, x^n ∂poissonMeasure 1) = Real.exp (x-1) := by
  rw [integral_poissonMeasure]
  convert! ((NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-1))).tsum_eq using 1
  · simp only [NNReal.coe_one, one_pow, mul_one, smul_eq_mul]
    congr 1
    ext n
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring_nf


def cellMass (p : Test) (k : ℤ) := 1 - ∫ x, p.factor ((x : ℝ) + k) ∂uniform

lemma cellMass_sum (p : Test) : HasSum (cellMass p) p.mass := by
  convert! p.integrable_mass.hasSum_intervalIntegral_comp_add_int using 1
  funext k
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← uniform_map, integral_map measurable_subtype_coe.aemeasurable]
  · have hi : Integrable (fun x : unitInterval => p.factor ((x:ℝ) + k)) uniform :=
      (integrable_const (1:ℝ)).mono'
        (p.factor_cont.comp (continuous_subtype_val.add continuous_const)).aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (p.factor_mem _).1]
          exact (p.factor_mem _).2)
    rw [integral_sub (integrable_const (1:ℝ)) hi]
    simp [cellMass]
  · exact (continuous_const.sub (p.factor_cont.comp
      (continuous_id.add continuous_const))).aestronglyMeasurable

theorem cell_average (p : Test) (k : ℤ) :
    (∫ c, value p k c ∂cellLaw) = Real.exp (-(cellMass p k)) := by
  have hi : Integrable (value p k) cellLaw :=
    (integrable_const (1:ℝ)).mono' (value_cont p k).aestronglyMeasurable
      (.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (value_unit _ _ _).1]
        exact (value_unit _ _ _).2)
  let f := fun x : unitInterval => p.factor ((x : ℝ) + k)
  have hf : Measurable f := p.factor_cont.measurable.comp
    (measurable_subtype_coe.add measurable_const)
  rw [cellLaw, integral_prod _ hi, cellMass, neg_sub, ← poisson_gen]
  apply integral_congr_ae
  refine .of_forall fun n => ?_
  simpa only [value, f, Finset.prod_const, Finset.card_range] using
    integral_independent uniform (fun _ : ℕ => f) (fun _ => hf) (Finset.range n)

end BerryTabor.Poisson
