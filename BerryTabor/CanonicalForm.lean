module

public import BerryTabor.CanonicalMixed
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section


/-! # The sheared canonical one-form and its differential -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


def pair : V × V →L[ℝ] V × V →L[ℝ] ℝ :=
  let f := ContinuousLinearMap.fst ℝ V V
  let s := ContinuousLinearMap.snd ℝ V V
  let l := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)
  let c := ContinuousLinearMap.compL ℝ (V × V) V ℝ
  (c.flip f).comp (l.comp f) + (c.flip s).comp (l.comp s)

theorem pair_apply (u v : V × V) :
    pair u v = ⟪u.1,v.1⟫ + ⟪u.2,v.2⟫ := rfl

def form (p : V × V → V) (z : V × V → V × V) (y : V × V) := pair (p (z y),(z y).1)

variable {q p : V × V → V} {t : ℝ} {z : V × V → V × V} {y : V × V}

theorem InverseAt.smooth (h : InverseAt q p t z y) :
    ContDiffAt ℝ ∞ (form p z) y :=
  (show ContDiff ℝ ∞ (fun w : V × V => pair w) from ContinuousLinearMap.contDiff (F := V × V →L[ℝ] ℝ) _).contDiffAt.comp y ((h.2.1.2.1.comp y h.1).prodMk h.1.fst)

theorem InverseAt.dual (h : InverseAt q p t z y) (u v : V × V) :
    fderiv ℝ (form p z) y u v =
    ⟪fderiv ℝ p (z y) (fderiv ℝ z y u),v.1⟫ + ⟪(fderiv ℝ z y u).1, v.2⟫ := by
  have hz := (h.1.differentiableAt (by simp)).hasFDerivAt
  have hp := (h.2.1.2.1.differentiableAt (by simp)).hasFDerivAt
  have hl : HasFDerivAt (fun w : V × V => pair w) pair (p (z y),(z y).1) := ContinuousLinearMap.hasFDerivAt _
  have hd := HasFDerivAt.comp (G := V × V →L[ℝ] ℝ) y hl ((hp.comp y hz).prodMk hz.fst)
  exact congrArg (fun l : V × V →L[ℝ] V × V →L[ℝ] ℝ => l u v) hd.fderiv

end BerryTabor.Canonical
