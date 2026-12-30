module

public import BerryTabor.StationaryTaylor

@[expose] public section


/-! # Stationary phase with a uniform explicit error estimate -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


variable (q : Fin m → ℝ) (a : Amp m)

theorem mass_nonneg : 0 ≤ mass a := integral_nonneg fun _ => norm_nonneg _

theorem remainder (k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ‖evolve q a h - series q a k h‖ ≤ mass ((lap q ^ k) a) * h ^ k := by
  induction k generalizing a h with
  | zero => simpa [series] using flow_bound q a h
  | succ k ih =>
    let f := fun t => evolve q a t - series q a (k+1) t
    let g := fun t => evolve q (lap q a) t - series q (lap q a) k t
    have hz : f 0 = 0 := by dsimp only [f]; rw [flow_zero,series_zero,sub_self]
    have hd (t) : HasDerivWithinAt f (g t) (Icc 0 h) t :=
      ((flow_deriv q a t).sub (series_deriv q a k t)).hasDerivWithinAt
    have hb (t) (ht : t ∈ Ico 0 h) : ‖g t‖ ≤ mass ((lap q ^ k) (lap q a)) * h^k :=
      (ih (lap q a) ht.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 ht.2.le k) (mass_nonneg _))
    have he := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => hd t) hb h (right_mem_Icc.mpr hh)
    rw [hz,sub_zero,sub_zero,mul_assoc,← pow_succ] at he
    rw [pow_succ (lap q),mul_apply_eq_comp]
    exact he

/-- Arbitrary signature. The original, absolutely convergent oscillatory
integral is divided by the product of the principal square roots of
π / (-iπqᵢ/h). Every coefficient uses only derivatives at the critical
point, and the bound is valid for each h > 0. -/
theorem stationary_phase (hq : ∀ i, q i ≠ 0) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    ‖integral q a h - ∑ j ∈ Finset.range k, (h:ℂ)^j * jet q a j‖ ≤
      mass ((lap q ^ k) a) * h ^ k := by
  rw [integral_eq_evolve hq hh.ne']
  exact remainder q a k hh.le

end BerryTabor.Stationary
