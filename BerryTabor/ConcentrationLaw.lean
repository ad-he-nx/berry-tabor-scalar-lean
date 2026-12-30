module

public import BerryTabor.ConcentrationDiagonal
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section


/-!
# An explicit compact coefficient law

We use a normalized smooth bump supported on [-1,1]. Product coordinates
carry independent copies. A common vector space stores constant, linear,
and quadratic coordinates. At positive scales the quadratic coordinates
are ignored, so that the underlying draw has one uniform type.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Probe

def coefficientBump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def density : ℝ → ℝ := coefficientBump.normed volume

theorem density_smooth : ContDiff ℝ ∞ density := coefficientBump.contDiff_normed

theorem density_nonneg (x : ℝ) : 0 ≤ density x := coefficientBump.nonneg_normed x

theorem density_bound (x : ℝ) : density x ≤ 1 / (∫ y : ℝ, coefficientBump y) :=
  div_le_div_of_nonneg_right coefficientBump.le_one coefficientBump.integral_pos.le

theorem density_integral : ∫ x, density x = 1 := coefficientBump.integral_normed

theorem density_support : Function.support density = Set.Ioo (-1 : ℝ) 1 := by
  rw [density, ContDiffBump.support_normed_eq, Real.ball_eq_Ioo]
  simp [coefficientBump]

def realLaw : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (density x))

instance : IsProbabilityMeasure realLaw := by
  have hi : Integrable density volume := coefficientBump.integrable_normed
  have hp : 0 ≤ᵐ[volume] density := ae_of_all _ density_nonneg
  constructor
  rw [realLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hp, density_integral, ENNReal.ofReal_one]

theorem realLaw_ac : realLaw ≪ volume := withDensity_absolutelyContinuous _ _

theorem realLaw_in_interval : ∀ᵐ x ∂realLaw, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff, realLaw, withDensity_apply_eq_zero density_smooth.continuous.measurable.ennreal_ofReal]
  apply measure_mono_null (t := ∅) _ measure_empty
  intro x hx
  have hx' : x ∈ Function.support density := by
    intro h
    exact hx.1 (by simp [h])
  rw [density_support] at hx'
  exact (hx.2 (Set.Ioo_subset_Icc_self hx')).elim

abbrev Coeff := ↥(Set.Icc (-1 : ℝ) 1)

def coeffLaw : Measure Coeff := realLaw.comap Subtype.val

theorem coeffLaw_map : coeffLaw.map Subtype.val = realLaw := by
  rw [coeffLaw, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap]
  have hr : Set.range (Subtype.val : Coeff → ℝ) = Set.Icc (-1 : ℝ) 1 := by ext; simp
  rw [hr, Measure.restrict_eq_self_of_ae_mem realLaw_in_interval]

instance : IsProbabilityMeasure coeffLaw := by
  apply (Measure.isProbabilityMeasure_map_iff (f := Subtype.val) measurable_subtype_coe.aemeasurable).mp
  rw [coeffLaw_map]
  infer_instance

abbrev Axis (d : ℕ) := Option (Fin d) ⊕ (Fin d × Fin d)
abbrev CoeffVector (d : ℕ) := Axis d → Coeff

def vectorLaw (d : ℕ) : Measure (CoeffVector d) := Measure.pi (fun _ => coeffLaw)

instance (d : ℕ) : IsProbabilityMeasure (vectorLaw d) := by unfold vectorLaw; infer_instance

theorem vector_indep (d : ℕ) :
    iIndepFun (fun i (v : CoeffVector d) => (v i : ℝ)) (vectorLaw d) :=
  iIndepFun_pi (μ := fun _ => coeffLaw) (X := fun _ x => (x : ℝ))
    (fun _ => measurable_subtype_coe.aemeasurable)

theorem vector_marginal {d : ℕ} (i : Axis d) :
    (vectorLaw d).map (fun v => (v i : ℝ)) = realLaw := by
  have he : (vectorLaw d).map (Function.eval i) = coeffLaw := by
    rw [vectorLaw, Measure.pi_map_eval]
    simp
  rw [← coeffLaw_map, ← he, Measure.map_map measurable_subtype_coe (measurable_pi_apply i)]
  rfl

abbrev Draw (d : ℕ) := Index d → CoeffVector d

/-- All charts and all scales are sampled once. -/
def draws (d : ℕ) : Measure (Draw d) := Measure.infinitePi (fun _ => vectorLaw d)

instance (d : ℕ) : IsProbabilityMeasure (draws d) := by unfold draws; infer_instance

theorem marginal {d : ℕ} (q : Index d) :
    (draws d).map (fun ξ => ξ q) = vectorLaw d :=
  Measure.infinitePi_map_eval (fun _ => vectorLaw d) q

theorem draw_indep (d : ℕ) : iIndepFun (fun q (ξ : Draw d) => ξ q) (draws d) :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

end BerryTabor.Probe
