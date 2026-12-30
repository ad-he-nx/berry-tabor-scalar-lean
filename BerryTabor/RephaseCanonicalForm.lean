module

public import BerryTabor.RephaseConfiguration

@[expose] public section


/-! # Reconstruction of the symplectic differential from the tautological form -/
noncomputable section
namespace BerryTabor.Canonical
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p : V × V → V} {x : V × V}

theorem liouville_differential (hq : ContDiffAt ℝ ∞ q x) (hp : ContDiffAt ℝ ∞ p x)
    (u v : V × V) :
    fderiv ℝ (liouville q p) x u v =
      ⟪p x, fderiv ℝ (fderiv ℝ q) x u v⟫ + ⟪fderiv ℝ p x u, fderiv ℝ q x v⟫ -
        ⟪u.2, v.1⟫ := by
  let L : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let F := ContinuousLinearMap.fst ℝ V V
  let S := ContinuousLinearMap.snd ℝ V V
  let T := ((ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip F).comp (L.comp S)
  have dp := L.hasFDerivAt.comp x (hp.differentiableAt (by simp)).hasFDerivAt
  have dq := ((hq.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hd := (dp.clm_comp dq).sub T.hasFDerivAt
  exact congrArg (fun l : V × V →L[ℝ] V × V →L[ℝ] ℝ => l u v) hd.fderiv

theorem canonicalAt_iff_closed (hq : ContDiffAt ℝ ∞ q x) (hp : ContDiffAt ℝ ∞ p x) :
    CanonicalAt q p x ↔ ∀ u v, fderiv ℝ (liouville q p) x u v =
      fderiv ℝ (liouville q p) x v u := by
  refine ⟨fun h => h.liouville_closed,fun h => ⟨hq,hp,fun u v => ?_⟩⟩
  have he := h u v
  rw [liouville_differential hq hp,liouville_differential hq hp,
    hq.isSymmSndFDerivAt (by simp) u v] at he
  rw [real_inner_comm (fderiv ℝ q x u) (fderiv ℝ p x v),real_inner_comm u.1 v.2] at he
  linarith only [he]

theorem canonicalAt_of_tautological (hq : ContDiffAt ℝ ∞ q x) (hp : ContDiffAt ℝ ∞ p x)
    (he : liouville q p =ᶠ[𝓝 x] 0) : CanonicalAt q p x := by
  rw [canonicalAt_iff_closed hq hp,he.fderiv_eq (𝕜 := ℝ)]
  simp

end BerryTabor.Canonical
