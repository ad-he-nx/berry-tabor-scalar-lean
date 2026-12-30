module

public import BerryTabor.StationaryProfileTaylor

@[expose] public section


/-! # Uniform remainder estimate for the parameter expansion -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]

namespace Profile
variable (A : Profile P m) (p d : P) (w : E m)


theorem error (k : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ t, ‖(A.iter k).val p d w t‖ ≤ B) {h : ℝ} (hh : 0 ≤ h) :
    ‖A.val p d w h - A.series p d w k h‖ ≤ B * h^k := by
  induction k generalizing A h with
  | zero => simpa [series,iter] using hu h
  | succ k ih =>
    let f := fun t => A.val p d w t - A.series p d w (k+1) t
    let g := fun t => A.step.val p d w t - A.step.series p d w k t
    have hz : f 0 = 0 := by dsimp only [f]; rw [series_zero,sub_self]
    have hd (t) : HasDerivWithinAt f (g t) (Icc 0 h) t :=
      ((A.derivative p d w t).sub (A.series_deriv p d w k t)).hasDerivWithinAt
    have hb' (t) (ht : t ∈ Ico 0 h) : ‖g t‖ ≤ B * h^k :=
      (ih A.step hu ht.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 ht.2.le k) hb)
    have he := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => hd t) hb' h
      (right_mem_Icc.mpr hh)
    rw [hz,sub_zero,sub_zero,mul_assoc,← pow_succ] at he
    exact he

end Profile
end BerryTabor.Stationary
