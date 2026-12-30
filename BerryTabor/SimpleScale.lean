module

public import BerryTabor.Setwise
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section


/-!
# Local scaling by a simple density

Scale both the origin law and the test by the same nonnegative density.
The case of zero density therefore makes no contribution.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

def Test.scale (p : Test) (c : ℝ) (hc : 0 < c) : Test where
  f t := p.f (c*t)
  cont := p.cont.comp (continuous_const.mul continuous_id)
  nonneg _ := p.nonneg _
  compact := p.compact.comp_homeomorph (Homeomorph.mulLeft₀ c hc.ne')

lemma Test.scale_mass (p : Test) (c : ℝ) (hc : 0 < c) :
    (p.scale c hc).mass = c⁻¹ * p.mass := by
  change (∫ x : ℝ, 1 - p.factor (c*x)) = c⁻¹ * ∫ t : ℝ, 1 - p.factor t
  simpa only [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] using
    Measure.integral_comp_mul_left (fun t => 1 - p.factor t) c

/-- Linearized test with an arbitrary scale c. -/
def linearTest (p : Test) (X : Spectrum) (ε c e : ℝ) : ℝ :=
  ∏ i, p.factor (c * ((X.level i - e)/ε))

def weightedTest (p : Test) (X : Spectrum) (ε c e : ℝ) : ℝ :=
  c * linearTest p X ε c e

def weightedLimit (p : Test) (r : Profile) (c e : ℝ) : ℝ :=
  c * Real.exp (-(c⁻¹ * p.mass * r.r e))

lemma linearTest_mem (p : Test) (X : Spectrum) (ε c e : ℝ) :
    linearTest p X ε c e ∈ Icc (0 : ℝ) 1 :=
  Rare.prod_unit _ _ (fun _ => p.factor_mem _)

lemma weightedTest_measurable (p : Test) (X : Spectrum) (ε : ℝ)
    {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (fun e => weightedTest p X ε (w e) e) := by
  refine hw.mul (Finset.measurable_fun_prod _ ?_)
  intro i _
  exact p.factor_cont.measurable.comp
    (hw.mul ((measurable_const.sub measurable_id).div_const ε))

lemma weightedLimit_measurable (p : Test) (r : Profile)
    {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (fun e => weightedLimit p r (w e) e) :=
  hw.mul (Real.continuous_exp.measurable.comp
    (((hw.inv.mul measurable_const).mul r.measurable).neg))

lemma weightedTest_bound (p : Test) (X : Spectrum) (ε c e : ℝ) (hc : 0 ≤ c) :
    ‖weightedTest p X ε c e‖ ≤ c := by
  have hh := linearTest_mem p X ε c e
  rw [weightedTest, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hh.1)]
  exact mul_le_of_le_one_right hc hh.2

lemma weightedLimit_bound (p : Test) (r : Profile) (c e : ℝ) (hc : 0 ≤ c) :
    ‖weightedLimit p r c e‖ ≤ c := by
  have hn := mul_nonneg (mul_nonneg (inv_nonneg.mpr hc) p.mass_nonneg) (r.nonneg e)
  rw [weightedLimit, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hc (Rare.exp_neg_unit hn).2

def SetLaw (d : ℕ) (X : ℝ → Spectrum) (r : Profile) (ν : Measure ℝ) : Prop :=
  ∀ (p : Test) (S : Set ℝ), MeasurableSet S →
    Tendsto (fun h => ∫ e in S, physicalTest p (X h) (h^d) e ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e in S, r.laplace p e ∂ν))

lemma SetLaw.constant {d : ℕ} {X : ℝ → Spectrum} {r : Profile} {ν : Measure ℝ}
    (H : SetLaw d X r ν) (p : Test) {c : ℝ} (hc : 0 ≤ c)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun h => ∫ e in S, weightedTest p (X h) (h^d) c e ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e in S, weightedLimit p r c e ∂ν)) := by
  rcases hc.eq_or_lt with rfl | h
  · simp [weightedTest, weightedLimit]
  have hw := (H (p.scale c h) S hS).const_mul c
  simp only [← integral_const_mul, Profile.laplace, Profile.target, Test.scale_mass] at hw
  exact hw

lemma integral_simple_pieces (ν : Measure ℝ) (s : SimpleFunc ℝ ℝ)
    (g : ℝ → ℝ → ℝ) (hi : ∀ c ∈ s.range, Integrable (g c) ν) :
    (∫ e, g (s e) e ∂ν) = ∑ c ∈ s.range, ∫ e in (s ⁻¹' {c}), g c e ∂ν := by
  classical
  have he : (fun e => g (s e) e) = fun e =>
      ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (g c) e := by
    funext x
    rw [Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
    · exact (indicator_of_mem (show x ∈ s ⁻¹' {s x} from rfl) _).symm
    · intro c _ hc
      exact indicator_of_notMem (show x ∉ s ⁻¹' {c} from Ne.symm hc) _
  rw [he, integral_finsetSum _ (fun c hc => (hi c hc).indicator (s.measurableSet_fiber c))]
  exact Finset.sum_congr rfl fun c _ => integral_indicator (s.measurableSet_fiber c)

theorem SetLaw.simple {d : ℕ} {X : ℝ → Spectrum} {r : Profile}
    {ν : Measure ℝ} [IsFiniteMeasure ν] (H : SetLaw d X r ν) (p : Test)
    (s : SimpleFunc ℝ ℝ) (hs : ∀ e, 0 ≤ s e) :
    Tendsto (fun h => ∫ e, weightedTest p (X h) (h^d) (s e) e ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e, weightedLimit p r (s e) e ∂ν)) := by
  have hn := SimpleFunc.forall_mem_range.mpr hs
  have hi (h : ℝ) : ∀ c ∈ s.range, Integrable (weightedTest p (X h) (h^d) c) ν := by
    intro c hc
    exact (integrable_const c).mono'
      (weightedTest_measurable p _ _ (measurable_const (a := c))).aestronglyMeasurable
      (.of_forall fun e => weightedTest_bound _ _ _ _ _ (hn _ hc))
  have hl : ∀ c ∈ s.range, Integrable (weightedLimit p r c) ν := by
    intro c hc
    exact (integrable_const c).mono'
      (weightedLimit_measurable p _ (measurable_const (a := c))).aestronglyMeasurable
      (.of_forall fun e => weightedLimit_bound _ _ _ _ (hn _ hc))
  simp_rw [fun h => integral_simple_pieces ν s _ (hi h), integral_simple_pieces ν s _ hl]
  exact tendsto_finsetSum _ (fun c hc => H.constant p (hn c hc) (s.measurableSet_fiber c))

end BerryTabor
