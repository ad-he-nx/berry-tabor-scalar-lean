module

public import BerryTabor.CanonicalPlane
public import BerryTabor.BilinearSymbol
public import BerryTabor.LeftAction

@[expose] public section


/-! # Exact plane wave reduction with a smooth amplitude through h = 0 -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}


abbrev Input (m : ℕ) := ℝ × Point m
abbrev Column (m : ℕ) := Input m × E m × E m → ℂ

def incident (S : E m × E m → ℝ) (u : Input m × E m) := translated S (u.1.2,u.2)

def column (S : E m × E m → ℝ) (t : ℝ) (a : Column m) (h : ℝ) (u : Point m) :=
  plane S t (fun w => a ((h,w.1),w.2)) u h

theorem incoming_dot (hs : ContDiff ℝ ∞ S) (h : GeneratedAt q p t z S y) (x : E m) :
    Bilinear.mean (incident S) ((0,x,y),0) = (z y).1 := by
  let L : Input m × E m →L[ℝ] Point m × E m :=
    ((ContinuousLinearMap.snd ℝ ℝ (Point m)).comp
      (ContinuousLinearMap.fst ℝ (Input m) (E m))).prod
      (ContinuousLinearMap.snd ℝ (Input m) (E m))

  have he := ((translated_smooth hs).differentiable (by simp) (L ((0,x,y),0))).hasFDerivAt.comp
    ((0,x,y),0) L.hasFDerivAt
  rw [← incoming h x]
  apply (InnerProductSpace.toDual ℝ (E m)).injective
  ext v
  rw [Bilinear.mean,Bilinear.mean,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,Bilinear.quotient_zero,Bilinear.quotient_zero,
    show fderiv ℝ (incident S) ((0,x,y),0) = _ from he.fderiv]
  rfl

theorem column_symbol (hs : ContDiff ℝ ∞ S) {a : Column m} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (t : ℝ) :
    ∃ b : Input m → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ h : ℝ, 0 < h → ∀ u, column S t a h u =
        b (h,u) * Bilinear.oscillation h (phase S t u)) ∧
      (∀ y, GeneratedAt q p t z S y → ∀ x : E m,
        b (0,x,y) = a ((0,x,y),0,(z y).1)) := by

  have hf : ContDiff ℝ ∞ (incident S) :=
    (translated_smooth hs).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let τ := ContinuousLinearMap.fst ℝ ℝ (Point m)
  refine ⟨Bilinear.symbol hf hc ha τ,Bilinear.smooth_symbol hf hc ha τ,
    Bilinear.compact_symbol hf hc ha τ,?_,?_⟩
  · intro h hh u
    rw [column,plane_eq,Bilinear.exact_symbol hf hc ha τ _ hh,mul_comm]
    rfl
  · intro y hy x
    rw [Bilinear.zero_symbol hf hc ha τ _ rfl,incoming_dot hs hy]

end BerryTabor.Canonical

