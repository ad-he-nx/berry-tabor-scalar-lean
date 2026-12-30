module

public import BerryTabor.RareBranch
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section


/-!
# Change of variables on a branch

The same formula applies to a coefficient density on [-1,1] and to Lebesgue
measure along an action slice. The latter density can jump at the endpoints.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Branch

variable {a b m : ℝ} (B : Branch a b m)

/-- The density of the image of w(x) dx on [a,b]. -/
def density (w : ℝ → ℝ) (e : ℝ) : ℝ :=
  (Icc (B.f a) (B.f b)).indicator (fun t => w (B.inv t) / B.J (B.inv t)) e

lemma density_of_mem (w : ℝ → ℝ) {e : ℝ} (he : e ∈ Icc (B.f a) (B.f b)) :
    B.density w e = w (B.inv e) / B.J (B.inv e) :=
  indicator_of_mem he _

lemma density_of_notMem (w : ℝ → ℝ) {e : ℝ} (he : e ∉ Icc (B.f a) (B.f b)) :
    B.density w e = 0 :=
  indicator_of_notMem he _

lemma density_at (w : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    B.density w (B.f x) = w x / B.J x := by
  rw [B.density_of_mem w (B.image ▸ mem_image_of_mem B.f hx), B.inv_apply x hx]

lemma density_nonneg {w : ℝ → ℝ} (hw : ∀ x ∈ Icc a b, 0 ≤ w x) (e : ℝ) :
    0 ≤ B.density w e :=
  indicator_nonneg (fun t _ => div_nonneg (hw _ (B.mem t)) (B.pos.le.trans
    (B.lower _ (B.mem t)))) _

lemma density_bound {w : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x ∈ Icc a b, w x ≤ C) (e : ℝ) : B.density w e ≤ C / m := by
  by_cases he : e ∈ Icc (B.f a) (B.f b)
  · rw [B.density_of_mem w he]
    exact (div_le_div_of_nonneg_right (hw _ (B.mem e)) (B.pos.le.trans
      (B.lower _ (B.mem e)))).trans (div_le_div_of_nonneg_left hC B.pos (B.lower _ (B.mem e)))
  · rw [B.density_of_notMem w he]
    exact div_nonneg hC B.pos.le

lemma density_measurable {w : ℝ → ℝ} (hw : Measurable w) (hj : Measurable B.J) :
    Measurable (B.density w) :=
  ((hw.comp B.inv_cont.measurable).div (hj.comp B.inv_cont.measurable)).indicator measurableSet_Icc

/-- Identify the pushforward as a measure, with no global injectivity assumption. -/
theorem pushforward (w : ℝ → ℝ) (hf : Measurable B.f) :
    ((volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (w x))).map B.f =
      volume.withDensity (fun e => ENNReal.ofReal (B.density w e)) := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs]
  let g : ℝ → ℝ≥0∞ := s.indicator (fun e => ENNReal.ofReal (B.density w e))
  have hg : (∫⁻ e, g e) = ∫⁻ e in B.f '' Icc a b, g e := by
    rw [B.image, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun e => ?_
    by_cases he : e ∈ Icc (B.f a) (B.f b)
    · rw [indicator_of_mem he]
    · rw [indicator_of_notMem he]
      by_cases hs' : e ∈ s
      · simp [g,hs',B.density_of_notMem w he]
      · simp [g,hs']
  rw [hg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun x hx => (B.derivative x hx).hasDerivWithinAt) B.mono.injOn g]
  refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hp := B.pos.trans_le (B.lower x hx)
  by_cases hs' : B.f x ∈ s
  · have hm : x ∈ B.f ⁻¹' s := hs'
    unfold g
    rw [indicator_of_mem hm, indicator_of_mem hs', B.density_at w hx,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  · have hm : x ∉ B.f ⁻¹' s := hs'
    simp [g,hs',hm]

/-- If the weight vanishes at the two endpoints, the clamped expression is
valid on the whole line without an indicator. -/
theorem density_clamped {w : ℝ → ℝ} (ha : w a = 0) (hb : w b = 0) (e : ℝ) :
    B.density w e = w (B.inv e) / B.J (B.inv e) := by
  by_cases he : e ∈ Icc (B.f a) (B.f b)
  · exact B.density_of_mem w he
  rw [B.density_of_notMem w he]
  rcases not_and_or.mp he with h | h
  · rw [B.inv_before e (not_le.mp h).le, ha, zero_div]
  · rw [B.inv_after e (not_le.mp h).le, hb, zero_div]

theorem uniform_pushforward (hf : Measurable B.f) :
    (volume.restrict (Icc a b)).map B.f =
      volume.withDensity (fun e => ENNReal.ofReal (B.density (fun _ => 1) e)) := by
  simpa using B.pushforward (fun _ => 1) hf

end BerryTabor.Rare.Branch
