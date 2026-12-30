module

public import BerryTabor.BilinearPull
public import BerryTabor.BilinearZero

@[expose] public section


/-! # Local left quantization acting on oscillatory kernels -/
noncomputable section
namespace BerryTabor.Left
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev Params (m : ℕ) (Z : Type) := ℝ × E m × Z
abbrev Data (m : ℕ) := ℝ × E m × E m
variable {φ : E m × Z → ℝ} {a : Params m Z → ℂ} {b : Data m → ℂ}

def displaced (φ : E m × Z → ℝ) (u : Params m Z × E m) :=
  φ (u.1.2.1 + u.2,u.1.2.2)

def product (a : Params m Z → ℂ) (b : Data m → ℂ) (u : Params m Z × E m × E m) :=
  b (u.1.1,u.1.2.1,u.2.2) * a (u.1.1,u.1.2.1+u.2.1,u.1.2.2)

theorem displaced_smooth (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (displaced φ) := by unfold displaced; fun_prop

theorem product_smooth (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (product a b) := by unfold product; fun_prop


omit [NormedSpace ℝ Z] in
theorem product_compact (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (product a b) := by
  let g (r : Params m Z × Data m) :=
    ((r.1.1,r.2.2.1,r.1.2.2),r.1.2.1-r.2.2.1,r.2.2.2)
  have hg : Continuous g := by unfold g; fun_prop
  refine HasCompactSupport.of_support_subset_isCompact ((ha.prod hb).image hg) ?_
  rintro ⟨⟨h,x,z⟩,v,w⟩ hu
  have ha' : a (h,x+v,z) ≠ 0 := right_ne_zero_of_mul hu
  have hb' : b (h,x,w) ≠ 0 := left_ne_zero_of_mul hu
  exact ⟨((h,x+v,z),h,x,w),⟨subset_closure ha',subset_closure hb'⟩,by simp [g]⟩

def action (b : Data m → ℂ) (h : ℝ) (x : E m) (u : E m → ℂ) :=
  (∫ r : E m × E m, b (h,x,r.2) * u (x+r.1) *
    Bilinear.oscillation h (-⟪r.2,r.1⟫)) / (h:ℂ)^m

def wave (φ : E m × Z → ℝ) (a : Params m Z → ℂ) (h : ℝ) (z : Z) (x : E m) :=
  a (h,x,z) * Bilinear.oscillation h (φ (x,z))

end BerryTabor.Left

