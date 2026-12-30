module

public import BerryTabor.RarePhaseLeading
public import BerryTabor.RarePhaseFrame
public import BerryTabor.CanonicalPatch
public import BerryTabor.CanonicalColumn

@[expose] public section


/-!
# Shifted columns of the sheared canonical phase

The angle-action pair is integrated out before applying the scalar
right factor. The resulting smooth amplitude has a pointwise principal
value equal to the original amplitude times the angle symbol, evaluated
at the input of the canonical transformation. The physical projection
of the graph need not be regular.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal
open Nonstationary (Variables)

variable {m d : ℕ} (e : Variables m ≃L[ℝ] Space d × Space d)
    {q p : Space d × Space d → Space d}
    {z : Space d × Space d → Space d × Space d}
    {S : Space d × Space d → ℝ} {a : Canonical.Column d}
    {t : ℝ} {D : Set (Space d)}

def unpack : (Variables m × Space d) ≃L[ℝ] Canonical.Point d :=
  (e.prodCongr (ContinuousLinearEquiv.refl ℝ (Space d))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)

def columnPhase (S : Space d × Space d → ℝ) (t : ℝ) (r : Variables m × Space d) :=
  (2 * Real.pi) * Canonical.phase S t (unpack e r)

theorem columnPhase_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) :
    ContDiff ℝ ∞ (columnPhase e S t) :=
  contDiff_const.mul ((Canonical.smooth_phase hs t).comp (unpack e).contDiff)

theorem columnPhase_action (hs : ContDiff ℝ ∞ S) (x : Variables m) (ξ : Space d)
    (hg : Canonical.GeneratedAt q p t z S ((e x).2,ξ)) (v : Space d) :
    fderiv ℝ (columnPhase e S t) (x,ξ) (0,v) =
      ⟪(2 * Real.pi) • (z ((e x).2,ξ)).1,v⟫ := by
  let r := (x,ξ)
  have he := (((Canonical.smooth_phase hs t).differentiable (by simp))
    (unpack e r)).hasFDerivAt.comp r (unpack e).hasFDerivAt
  have hh := he.const_mul (2 * Real.pi)
  rw [show fderiv ℝ (columnPhase e S t) (x,ξ) = _ from hh.fderiv]
  change 2 * Real.pi * fderiv ℝ (Canonical.phase S t) ((e x).1,(e x).2,ξ)
    ((e 0).1,(e 0).2,v) = _
  rw [hg.differential,map_zero,real_inner_smul_left]
  simp

theorem canonical_shift (hs : ContDiff ℝ ∞ S) (A : Arg (Variables m) d → ℂ)
    (b : Polar.Factor D) (x : Variables m) (ξ : Space d)
    (hg : Canonical.GeneratedAt q p t z S ((e x).2,ξ)) :
    shifted (columnPhase e S t) A b (0,x,ξ) =
      A (0,x,ξ) * b.f ξ (Angular.project (coord d (z ((e x).2,ξ)).1)) := by
  rw [shifted_zero (columnPhase_smooth e hs _) A b x ξ _ (columnPhase_action e hs x ξ hg),
    angle,inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0)]

theorem phase_unit (h s : ℝ) :
    cycle ((2 * Real.pi * s) / h) = Bilinear.oscillation h s := by
  unfold cycle Bilinear.oscillation
  congr 1
  push_cast
  ring

theorem reduce_column (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (t : ℝ) :
    ∃ A : Arg (Variables m) d → ℂ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      (∀ h : ℝ, 0 < h → ∀ ξ x,
        Canonical.column S t a h (unpack e (x,ξ)) = kernel (columnPhase e S t) A h ξ x) ∧
      (∀ x ξ, Canonical.GeneratedAt q p t z S ((e x).2,ξ) →
        A (0,x,ξ) = a ((0,unpack e (x,ξ)),0,(z ((e x).2,ξ)).1)) := by
  obtain ⟨B,hB,hBc,he,h0⟩ :=
    Canonical.column_symbol (q := q) (p := p) (z := z) hs ha hc t
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (unpack e)
  refine ⟨B ∘ L,hB.comp L.contDiff,hBc.comp_homeomorph L.toHomeomorph,?_,?_⟩
  · intro h hh ξ x
    rw [he h hh,kernel,columnPhase,phase_unit,mul_comm]
    rfl
  · exact fun x ξ hg => h0 _ hg (e x).1

end BerryTabor.PhaseShift
