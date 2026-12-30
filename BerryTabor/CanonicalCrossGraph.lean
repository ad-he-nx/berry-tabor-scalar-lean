module

public import BerryTabor.CanonicalCross

@[expose] public section


/-!
# Shared physical covectors for two unrelated canonical patches

Each phase ignores the auxiliary directions belonging to its partner.
At a stationary point in its own auxiliary directions, the same
configuration-space readout recovers its physical position and momentum.
-/

noncomputable section
namespace BerryTabor.Canonical.Cross

open Stationary Set
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {L R : Set (E d)}
    {q p : E d × E d → E d} {r : E d × E d} {t s : ℝ}

def readout (e : Split d) (v : E (d+(d+d))) (ℓ : E (d+(d+d)) →L[ℝ] ℝ) :
    E d × E d :=
  ((e v).1,(InnerProductSpace.toDual ℝ (E d)).symm
    ((2 * Real.pi)⁻¹ • ℓ.comp (e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (E d) (E d × E d)))))

theorem readout_eq (e : Split d) (v : E (d+(d+d))) (ℓ : E (d+(d+d)) →L[ℝ] ℝ)
    {x ξ : E d} (hx : (e v).1 = x)
    (hξ : ∀ w : E d, ℓ (e.symm (w,0,0)) = (2 * Real.pi) * ⟪ξ,w⟫) :
    readout e v ℓ = (x,ξ) := by
  unfold readout
  refine Prod.ext hx ((InnerProductSpace.toDual ℝ (E d)).injective ?_)
  dsimp only
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro w
  change (2 * Real.pi)⁻¹ * ℓ (e.symm (w,0,0)) = ⟪ξ,w⟫
  rw [hξ,inv_mul_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0)]

theorem left_deriv (e : Split d) (G : Patch q p r t) (u : Params L R)
    (v w : E (d+(d+d))) :
    fderiv ℝ (left e G.S t u) v w = (2 * Real.pi) *
      fderiv ℝ (phase G.S t) ((e v).1,(e v).2.1,u.2.1.val)
        ((e w).1,(e w).2.1,0) := by
  let f (z : E (d+(d+d))) := ((e z).1,(e z).2.1,u.2.1.val)
  have he : HasFDerivAt e e.toContinuousLinearMap v := e.toContinuousLinearMap.hasFDerivAt
  have hf := he.fst.prodMk (he.snd.fst.prodMk (hasFDerivAt_const u.2.1.val v))
  have hg := ((smooth_phase G.smooth t).differentiable (by simp) (f v)).hasFDerivAt
  have hh := (HasFDerivAt.comp (f := f) v hg hf).const_mul (2 * Real.pi)
  rw [show fderiv ℝ (left e G.S t u) v = _ from hh.fderiv]
  rfl

theorem left_inactive (e : Split d) (G : Patch q p r t) (u : Params L R)
    (v w : E (d+(d+d))) (hw : w ∈ auxR e) :
    fderiv ℝ (left e G.S t u) v w = 0 := by
  obtain ⟨y,rfl⟩ := hw
  rw [left_deriv,ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg ((2 * Real.pi) * ·) (map_zero _)).trans (mul_zero _)

theorem left_graph (e : Split d) (G : Patch q p r t) (u : Params L R)
    (v : E (d+(d+d))) (hD : ((e v).2.1,u.2.1.val) ∈ G.D)
    (hz : ∀ w ∈ auxL e, fderiv ℝ (left e G.S t u) v w = 0) :
    readout e v (fderiv ℝ (left e G.S t u) v) =
      (q (G.z ((e v).2.1,u.2.1.val)),p (G.z ((e v).2.1,u.2.1.val))) := by
  have hg := G.good _ hD
  have hx : (e v).1 = q (G.z ((e v).2.1,u.2.1.val)) := by
    refine (hg.stationary G.pos.ne' _).mp (fun y => ?_)
    have hy := hz (e.symm (0,y,0)) ⟨y,rfl⟩
    rw [left_deriv,ContinuousLinearEquiv.apply_symm_apply] at hy
    exact (mul_eq_zero.mp hy).resolve_left (by positivity)
  refine readout_eq e v _ hx (fun w => ?_)
  rw [left_deriv,ContinuousLinearEquiv.apply_symm_apply,hx,hg.graph G.pos.ne']
  simp

theorem right_deriv (e : Split d) (H : Patch q p r s) (u : Params L R)
    (v w : E (d+(d+d))) :
    fderiv ℝ (right e H.S s u) v w = (2 * Real.pi) *
      fderiv ℝ (phase H.S s) ((e v).1,(e v).2.2,u.2.2.val)
        ((e w).1,(e w).2.2,0) := by
  let f (z : E (d+(d+d))) := ((e z).1,(e z).2.2,u.2.2.val)
  have he : HasFDerivAt e e.toContinuousLinearMap v := e.toContinuousLinearMap.hasFDerivAt
  have hf := he.fst.prodMk (he.snd.snd.prodMk (hasFDerivAt_const u.2.2.val v))
  have hg := ((smooth_phase H.smooth s).differentiable (by simp) (f v)).hasFDerivAt
  have hh := (HasFDerivAt.comp (f := f) v hg hf).const_mul (2 * Real.pi)
  rw [show fderiv ℝ (right e H.S s u) v = _ from hh.fderiv]
  rfl

theorem right_inactive (e : Split d) (H : Patch q p r s) (u : Params L R)
    (v w : E (d+(d+d))) (hw : w ∈ auxL e) :
    fderiv ℝ (right e H.S s u) v w = 0 := by
  obtain ⟨y,rfl⟩ := hw
  rw [right_deriv,ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg ((2 * Real.pi) * ·) (map_zero _)).trans (mul_zero _)

theorem right_graph (e : Split d) (H : Patch q p r s) (u : Params L R)
    (v : E (d+(d+d))) (hD : ((e v).2.2,u.2.2.val) ∈ H.D)
    (hz : ∀ w ∈ auxR e, fderiv ℝ (right e H.S s u) v w = 0) :
    readout e v (fderiv ℝ (right e H.S s u) v) =
      (q (H.z ((e v).2.2,u.2.2.val)),p (H.z ((e v).2.2,u.2.2.val))) := by
  have hg := H.good _ hD
  have hx : (e v).1 = q (H.z ((e v).2.2,u.2.2.val)) := by
    refine (hg.stationary H.pos.ne' _).mp (fun y => ?_)
    have hy := hz (e.symm (0,0,y)) ⟨y,rfl⟩
    rw [right_deriv,ContinuousLinearEquiv.apply_symm_apply] at hy
    exact (mul_eq_zero.mp hy).resolve_left (by positivity)
  refine readout_eq e v _ hx (fun w => ?_)
  rw [right_deriv,ContinuousLinearEquiv.apply_symm_apply,hx,hg.graph H.pos.ne']
  simp

end BerryTabor.Canonical.Cross
