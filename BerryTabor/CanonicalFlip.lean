module

public import BerryTabor.CanonicalCompressions

@[expose] public section


/-! # Reversing the frequency difference at a fixed action midpoint -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} {W : Window F}

open Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

namespace Window.Column
variable (C D : W.Column)

namespace Product
variable {C D}


theorem reverse_midpoint (θ : Offset m) (h : ℝ) (z w : Label m) :
    Stationary.midpoint θ h (z+w) (-w) = Stationary.midpoint θ h z w := by
  have hn : integerAction m (-w) = -integerAction m w := by
    apply Subtype.ext
    apply (coord m).injective
    simp only [Submodule.coe_neg,map_neg,integerAction_coord]
    funext i
    simp
  rw [Stationary.midpoint,Stationary.midpoint,integerAction_add,hn,mid_neg]

theorem center_twist {h : ℝ} (hh : 0 < h) (x : E m) (w : Label m) :
    ∃ θ : Offset m, Stationary.midpoint θ h 0 w = x := by
  refine ⟨fun _ _ => h⁻¹ • (x - (h/2) • (integerAction m w : E m)) -
    (integerAction m 0 : E m),?_⟩
  rw [Stationary.midpoint,Toroidal.mid,add_sub_cancel,smul_inv_smul₀ hh.ne',sub_add_cancel]

theorem flip (R : Product C D) (T : Product D C) {h : ℝ} (hh : 0 < h)
    (x : E m) (w : Label m) :
    R.series.value h x (-w) = conj (T.series.value h x w) := by
  obtain ⟨θ,rfl⟩ := center_twist hh x w
  rw [← T.entry θ hh,← reverse_midpoint,← R.entry θ hh,add_neg_cancel_right,
    inner_conj_symm]

end Product
end Window.Column
end BerryTabor.Canonical
