module

public import BerryTabor.CanonicalForm
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section


/-!
# The Liouville form of a canonical map

The difference between the pulled-back and original tautological one-forms
is closed. In angle coordinates it inherits the periods of the canonical map.
-/

noncomputable section
namespace BerryTabor.Canonical

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def liouville (q p : V × V → V) (x : V × V) : V × V →L[ℝ] ℝ :=
  (innerSL ℝ (p x)).comp (fderiv ℝ q x) -
    (innerSL ℝ x.2).comp (ContinuousLinearMap.fst ℝ V V)

theorem liouville_apply (q p : V × V → V) (x v : V × V) :
    liouville q p x v = ⟪p x, fderiv ℝ q x v⟫ - ⟪x.2, v.1⟫ := rfl

variable {q p : V × V → V} {x : V × V}

theorem CanonicalAt.liouville_smooth (h : CanonicalAt q p x) :
    ContDiffAt ℝ ∞ (liouville q p) x := by
  let L : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  exact ((L.contDiff.contDiffAt.comp x h.2.1).clm_comp
    (h.1.fderiv_right (m := ∞) (by simp))).sub
    ((L.contDiff.contDiffAt.comp x contDiffAt_snd).clm_comp contDiffAt_const)

theorem CanonicalAt.liouville_deriv (h : CanonicalAt q p x) (u v : V × V) :
    fderiv ℝ (liouville q p) x u v =
      ⟪p x, fderiv ℝ (fderiv ℝ q) x u v⟫ + ⟪fderiv ℝ p x u, fderiv ℝ q x v⟫ -
        ⟪u.2, v.1⟫ := by
  let L : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let F := ContinuousLinearMap.fst ℝ V V
  let S := ContinuousLinearMap.snd ℝ V V
  let T := ((ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip F).comp (L.comp S)
  have hp := L.hasFDerivAt.comp x (h.2.1.differentiableAt (by simp)).hasFDerivAt
  have hq := ((h.1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hd := (hp.clm_comp hq).sub T.hasFDerivAt
  exact congrArg (fun l : V × V →L[ℝ] V × V →L[ℝ] ℝ => l u v) hd.fderiv

theorem CanonicalAt.liouville_closed (h : CanonicalAt q p x) (u v : V × V) :
    fderiv ℝ (liouville q p) x u v = fderiv ℝ (liouville q p) x v u := by
  rw [h.liouville_deriv,h.liouville_deriv,h.1.isSymmSndFDerivAt (by simp) u v,
    real_inner_comm (fderiv ℝ q x u) (fderiv ℝ p x v),real_inner_comm u.1 v.2]
  linarith only [h.2.2 u v]

theorem liouville_translate {v : V}
    (hq : ∀ᶠ y in 𝓝 x, q (y + (v,0)) = q y) (hp : p (x + (v,0)) = p x) :
    liouville q p (x + (v,0)) = liouville q p x := by
  have he : (fun y => q (y + (v,0))) =ᶠ[𝓝 x] q := hq
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  apply ContinuousLinearMap.ext
  intro u
  rw [liouville_apply,liouville_apply,hp,hd,Prod.snd_add,add_zero]

theorem liouville_periodic {D : Set V} (ho : IsOpen D) (hx : x.2 ∈ D) {v : V}
    (hq : ∀ y : V × V, y.2 ∈ D → q (y + (v,0)) = q y)
    (hp : ∀ y : V × V, y.2 ∈ D → p (y + (v,0)) = p y) :
    liouville q p (x + (v,0)) = liouville q p x := by
  refine liouville_translate ?_ (hp x hx)
  filter_upwards [continuous_snd.continuousAt.eventually (ho.mem_nhds hx)] with y hy
  exact hq y hy

end BerryTabor.Canonical
