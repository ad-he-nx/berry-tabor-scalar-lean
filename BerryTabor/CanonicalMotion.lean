module

public import BerryTabor.StationaryProfileExpansion
public import BerryTabor.StationaryMatrices
public import BerryTabor.RarePolarDifferences
public import BerryTabor.RareAngularFourier

@[expose] public section


/-! # The shifted action midpoint and the direction of expansion -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary Stationary.Profile Toroidal IntegralActions Filter Set Topology
open Rare.Box (Label)
open scoped ContDiff FourierTransform

variable {m : ℕ}


def center (x : E m) : PairBase m := (0,x,x)

def displacement (w : Label m) : PairBase m :=
  (1,(1/2:ℝ) • (integerAction m w : E m),(-1/2:ℝ) • (integerAction m w : E m))

def motion (w : Label m) : PairBase m := (factor w)⁻¹ • displacement w

theorem motion_norm (w : Label m) : ‖motion w‖ ≤ 1 := by
  have hp := factor_pos w
  rw [motion,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
  rw [displacement,Prod.norm_def,Prod.norm_def,norm_smul,norm_smul,norm_one]
  have hx : 0 ≤ ‖(integerAction m w : E m)‖ := norm_nonneg _
  change _ ≤ 1 + ‖(integerAction m w : E m)‖
  norm_num [Real.norm_eq_abs]
  all_goals linarith

theorem shifted_midpoint (θ : Offset m) (h : ℝ) (z w : Label m) :
    center (Stationary.midpoint θ h z w) + (h * factor w) • motion w =
      (h,Polar.actionPoint θ h (z+w),Polar.actionPoint θ h z) := by
  rw [motion,smul_smul,mul_inv_cancel_right₀ (factor_pos w).ne']
  simp only [center,Stationary.midpoint,Toroidal.mid,displacement,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,
    zero_add,mul_one,Polar.actionPoint,integerAction_add,Submodule.coe_add]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> module

theorem shifted_difference (θ : Offset m) (h : ℝ) (z w : Label m) :
    Polar.actionPoint θ h z - Polar.actionPoint θ h (z+w) =
      -(h • (integerAction m w : E m)) := by
  simp only [Polar.actionPoint,integerAction_add,Submodule.coe_add]
  module

end BerryTabor.Canonical
