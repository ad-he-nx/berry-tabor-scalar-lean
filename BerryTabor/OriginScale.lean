module

public import BerryTabor.Subinterval

@[expose] public section


/-! # Equivariance of the law under simultaneous rescaling of levels and origin -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Topology Filter
open scoped ENNReal

variable {a b c : ℝ}

theorem uniform_scale (a b : ℝ) (hc : 0 < c) :
    (uniformBand a b).map (c * ·) = uniformBand (c*a) (c*b) := by
  have hm : Measurable (c * ·) := measurable_const.mul measurable_id
  have he : (c * ·) ⁻¹' Icc (c*a) (c*b) = Icc a b := by
    ext x
    exact and_congr (mul_le_mul_iff_right₀ hc) (mul_le_mul_iff_right₀ hc)
  ext s hs
  rw [Measure.map_apply hm hs, uniformBand, uniformBand, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply (hm hs),Measure.restrict_apply hs,← he,← preimage_inter,
    Real.volume_preimage_mul_left hc.ne',smul_eq_mul,smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul' (abs_nonneg _),abs_of_pos (inv_pos.mpr hc),
    ← mul_sub,mul_inv_rev]


theorem interval_scale (F : ℝ → ℝ) (hab : a < b) (P : Spectrum) (ε : ℝ)
    (hc : 0 < c) : intervalLaw (fun x => c * F x) (mul_lt_mul_of_pos_left hab hc) P ε =
      intervalLaw F hab P (ε / c) := by
  apply Subtype.ext
  change Measure.map (Counting.translate P (fun x => c * F x) ε) (uniformBand (c*a) (c*b)) =
    Measure.map (Counting.translate P F (ε / c)) (uniformBand a b)
  rw [← uniform_scale a b hc,Measure.map_map
    (Counting.continuous_translate _ _ _).measurable (show Measurable (c * ·) from measurable_const.mul measurable_id)]
  congr 1
  funext u
  unfold Function.comp Counting.translate
  congr 1
  funext i
  rw [← mul_sub,div_div_eq_mul_div,mul_comm]

end BerryTabor
