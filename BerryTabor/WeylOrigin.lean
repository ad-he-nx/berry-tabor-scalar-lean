module

public import BerryTabor.OriginScale
public import BerryTabor.AllOrigins

@[expose] public section


/-! # The uniform origin in the h-dependent Weyl interval -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal

variable {a c h : ℝ} {d : ℕ}

/-- At positive h the only randomness is X uniform on
[h^(-d) a,h^(-d) c]. The process sums deltas at h^(-d) F(λ) - X. -/
def weylOrigin (F : ℝ → ℝ) (hac : a < c) (P : Spectrum) (d : ℕ) (h : ℝ) :
    ProbabilityMeasure Counting :=
  if hh : 0 < h then
    intervalLaw (fun x => (h^d)⁻¹ * F x)
      (mul_lt_mul_of_pos_left hac (inv_pos.mpr (pow_pos hh d))) P 1
  else intervalLaw F hac P (h^d)

theorem weylOrigin_eq (F : ℝ → ℝ) (hac : a < c) (P : Spectrum) (d : ℕ) (h : ℝ) :
    weylOrigin F hac P d h = intervalLaw F hac P (h^d) := by
  rw [weylOrigin]
  split
  · next hh => rw [interval_scale F hac P 1 (inv_pos.mpr (pow_pos hh d)), one_div, inv_inv]
  rfl

end BerryTabor
