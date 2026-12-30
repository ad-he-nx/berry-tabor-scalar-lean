module

public import BerryTabor.RareNonstationaryField

@[expose] public section


/-!
# Uniform rapid decay for arbitrary nonstationary real phases

All parameters can range in a topological space. Only the joint
support of the amplitude must be compact. The derivative of the
phase is tested exclusively on this compact set, not everywhere.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Nonstationary

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [Fintype ι] (b : Module.Basis ι ℝ E)
    {φ : Z → E → ℝ} {a : Z → E → ℂ}
    {δ : ℝ} {K : Set (Z × E)}

omit [TopologicalSpace Z] in
theorem resolve (ha : supported a K) (hd : 0 < δ)
    (hs : ∀ z x, (z,x) ∈ K → δ ≤ score b (φ z) x) (z : Z) (x : E) :
    ∑ i, (fderiv ℝ (φ z) x (b i)) • component b δ (φ z) (a z) i x = a z x := by
  by_cases hx : (z,x) ∈ K
  · simp only [component,smul_smul,← mul_assoc,← pow_two,← Finset.sum_smul,← Finset.sum_mul]
    change (score b (φ z) x * reciprocalAway δ (score b (φ z) x)) • a z x = _
    rw [reciprocalAway_eq hd (hs z x hx),one_smul]
  simp [component,ha z x hx]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem reduce (hφ : Cube.Family φ) (ha : Cube.Family a)
    (hk : IsCompact K) (ht : supported a K) (hd : 0 < δ)
    (hs : ∀ z x, (z,x) ∈ K → δ ≤ score b (φ z) x) (z : Z) (h : ℝ) (hh : 0 < h) :
    osc μ (φ z) (a z) h = Complex.I * h * osc μ (φ z) (descend b δ (φ z) (a z)) h := by
  let c (i : ι) := component b δ (φ z) (a z) i
  let f (i : ι) := fun x => fderiv ℝ (φ z) x (b i) • c i x
  have hc (i) : ContDiff ℝ ∞ (c i) := (component_family b δ hφ ha i).smooth z
  have hco (i) : HasCompactSupport (c i) := (ht.component b δ φ i).compact hk z
  have hf (i) : ContDiff ℝ ∞ (f i) :=
    (((hφ.smooth z).fderiv_right (by simp)).clm_apply contDiff_const).smul (hc i)
  have hfo (i) : HasCompactSupport (f i) :=
    HasCompactSupport.of_support_subset_isCompact (hco i)
      (fun x hx => by_contra (fun hn => hx (by
        change _ • c i x = _
        rw [image_eq_zero_of_notMem_tsupport hn,smul_zero])))
  have he : a z = fun x => ∑ i, f i x := funext fun x => (resolve b ht hd hs z x).symm
  calc
    _ = ∑ i, osc μ (φ z) (f i) h := by
      conv_lhs => rw [he]
      simp only [osc,Finset.sum_mul]
      exact integral_finsetSum _ (fun i _ => integrable (hφ.smooth z) (hf i) (hfo i) h)
    _ = ∑ i, Complex.I * h * osc μ (φ z) (directional (c i) (b i)) h :=
      Finset.sum_congr rfl fun i _ => one_step μ (hφ.smooth z) (hc i) (hco i) hh _
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg (Complex.I * h * ·)
      simp only [osc,descend,Finset.sum_mul]
      exact (integral_finsetSum _ (fun i _ => integrable (hφ.smooth z)
        (directional_smooth (hc i) _) (directional_compact (hco i) _) h)).symm

theorem uniform (hφ : Cube.Family φ) (ha : Cube.Family a) (hk : IsCompact K)
    (hc : IsClosed K) (ht : supported a K) (hd : 0 < δ)
    (hs : ∀ z x, (z,x) ∈ K → δ ≤ score b (φ z) x) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z (h : ℝ), 0 < h → ‖osc μ (φ z) (a z) h‖ ≤ B*h^N := by
  induction N generalizing a with
  | zero =>
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ha.continuous.continuousOn
    let D : Set E := Prod.snd '' K
    have hc : IsCompact D := hk.image continuous_snd
    refine ⟨max C 0 * μ.real D,mul_nonneg (le_max_right _ _) measureReal_nonneg,?_⟩
    intro z h _
    have hz (x : E) (hx : x ∉ D) : a z x * wave (φ z) h x = 0 := by
      rw [ht z x (fun hn => hx ⟨(z,x),hn,rfl⟩),zero_mul]
    rw [pow_zero,mul_one,osc,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine norm_setIntegral_le_of_norm_le_const hc.measure_lt_top ?_
    intro x _
    rw [norm_mul,wave_norm,mul_one]
    by_cases hx : (z,x) ∈ K
    · exact (hC (z,x) hx).trans (le_max_left _ _)
    rw [ht z x hx,norm_zero]
    exact le_max_right _ _
  | succ N ih =>
    obtain ⟨B,hB,hb⟩ := ih (descend_family b δ hφ ha) (ht.descend b hc δ φ)
    refine ⟨B,hB,?_⟩
    intro z h hh
    rw [reduce b μ hφ ha hk ht hd hs z h hh,norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_of_nonneg hh.le,pow_succ',mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hb z h hh) hh.le

theorem decay (hφ : Cube.Family φ) (ha : Cube.Family a)
    (hk : HasCompactSupport (Function.uncurry a))
    (hne : ∀ p ∈ tsupport (Function.uncurry a), fderiv ℝ (φ p.1) p.2 ≠ 0) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z (h : ℝ), 0 < h → ‖osc μ (φ z) (a z) h‖ ≤ B*h^N := by
  let e := Module.finBasis ℝ E
  obtain ⟨δ,hd,hs⟩ := IsCompact.exists_forall_le' hk (score_family e hφ).continuous.continuousOn
    (fun p hp => score_positive e (hne p hp))
  exact uniform e μ hφ ha hk (isClosed_tsupport _)
    (fun z x hx => by change Function.uncurry a (z,x) = _; exact image_eq_zero_of_notMem_tsupport hx) hd (fun z x => hs (z,x)) N

end BerryTabor.Nonstationary
