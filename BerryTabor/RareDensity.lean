module

public import BerryTabor.RareModel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-!
# First moment at one lattice site

The marginal level density is evaluated at the reference energy with an
explicit error from translating the test across its support. The density
hypothesis is an equality of measures, independent of the test or energy.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

/-- A uniformly Lipschitz probability density for a single proposed level. -/
structure Marginal {U : Type*} [MeasurableSpace U] (μ : Measure U) (x : U → ℝ)
    (ρ : ℝ → ℝ) (K : ℝ) : Prop where
  continuous : Continuous ρ
  nonneg : ∀ t, 0 ≤ ρ t
  law : μ.map x = volume.withDensity (fun t => ENNReal.ofReal (ρ t))
  lipschitz : ∀ t e, |ρ t - ρ e| ≤ K * |t-e|

/-- Translation and scaling of the compact Laplace site test. -/
def bump (p : Test) (e ε t : ℝ) : ℝ := 1 - p.factor ((t-e)/ε)

lemma bump_nonneg (p : Test) (e ε t : ℝ) : 0 ≤ bump p e ε t :=
  sub_nonneg.mpr (p.factor_mem _).2

lemma bump_cont (p : Test) (e ε : ℝ) : Continuous (bump p e ε) :=
  continuous_const.sub (p.factor_cont.comp ((continuous_id.sub continuous_const).div_const ε))

lemma bump_support (p : Test) {R ε : ℝ} (hR : ∀ t, R < |t| → p.factor t = 1)
    (hε : 0 < ε) (e t : ℝ) (ht : bump p e ε t ≠ 0) : |t-e| ≤ R*ε := by
  by_contra! h
  have hh : R < |(t-e)/ε| := by
    rw [abs_div, abs_of_pos hε, lt_div_iff₀ hε]
    exact h
  exact ht (sub_eq_zero.mpr (hR _ hh).symm)

lemma bump_compact (p : Test) (e : ℝ) {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (bump p e ε) := by
  obtain ⟨R,_,hR⟩ := p.exists_radius
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := e-R*ε) (b := e+R*ε)) ?_
  intro t ht
  have h := abs_le.mp (bump_support p hR hε e t ht)
  constructor <;> linarith

lemma bump_integral (p : Test) (e : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ t, bump p e ε t) = ε * p.mass := by
  have ht := integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ => 1 - p.factor (t/ε)) e
  have hs := Measure.integral_comp_div (fun t => 1 - p.factor t) ε
  rw [abs_of_pos hε, smul_eq_mul] at hs
  exact ht.trans hs

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {x : U → ℝ}
    {ρ : ℝ → ℝ} {K : ℝ} (m : Marginal μ x ρ K)

include m in
lemma Marginal.integral (hx : Measurable x) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ u, g (x u) ∂μ) = ∫ t, ρ t * g t := by
  rw [← integral_map hx.aemeasurable hg.aestronglyMeasurable, m.law,
    integral_withDensity_eq_integral_toReal_smul m.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (m.nonneg _), smul_eq_mul]

include m in
/-- The expected test equals ε times its integrated mass times the site
density, up to a uniform error of order K ε². -/
theorem Marginal.site_error (hx : Measurable x) (p : Test) (e : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hR : ∀ t, R < |t| → p.factor t = 1) :
    |(∫ u, bump p e ε (x u) ∂μ) - ε * p.mass * ρ e| ≤ ε * (p.mass * K * R * ε) := by
  have hcont := bump_cont p e ε
  have hcomp := bump_compact p e hε
  have hb : Integrable (bump p e ε) volume :=
    hcont.integrable_of_hasCompactSupport hcomp
  have hi : Integrable (fun t => ρ t * bump p e ε t) volume :=
    (m.continuous.mul hcont).integrable_of_hasCompactSupport hcomp.mul_left
  rw [m.integral hx _ hcont.measurable, ← bump_integral p e hε]
  have hrw : (∫ t, bump p e ε t) * ρ e = ∫ t, ρ e * bump p e ε t := by
    rw [integral_const_mul, mul_comm]
  rw [hrw, ← integral_sub hi (hb.const_mul _)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ t, (K * (R*ε)) * bump p e ε t := by
      refine integral_mono (hi.sub (hb.const_mul _)).abs (hb.const_mul _) fun t => ?_
      dsimp only
      rw [← sub_mul, abs_mul, abs_of_nonneg (bump_nonneg _ _ _ _)]
      by_cases ht : bump p e ε t = 0
      · simp [ht]
      exact mul_le_mul_of_nonneg_right
        ((m.lipschitz t e).trans (mul_le_mul_of_nonneg_left (bump_support p hR hε e t ht) hK))
        (bump_nonneg _ _ _ _)
    _ = _ := by rw [integral_const_mul, bump_integral p e hε]; ring

end BerryTabor.Rare
