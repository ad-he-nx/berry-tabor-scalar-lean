module

public import BerryTabor.RarePhaseCanonical

@[expose] public section


/-!
# Graph pieces directly from the unsimplified plane-wave integral

The two variables for the input angle and action are eliminated by
the uniform bilinear calculation. The surviving amplitude retains
the original passive support and is exactly smooth across h = 0.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal
open Nonstationary (Variables)

variable {m d : ℕ} (e : Variables m ≃L[ℝ] Space d × Space d)
    {S : Space d × Space d → ℝ} {a : Canonical.Column d}
    {t : ℝ} {D : Set (Space d)} {O : Set (Variables m)}
    {Y : Type} {w : ℝ → Y → Variables m → ℂ}

def planePatch (hs : ContDiff ℝ ∞ S) (t : ℝ) (O : Set (Variables m))
    (hw : ∀ h v, Integrable (w h v)) : Patch Y d where
  n := m
  O := O
  phase := columnPhase e S t
  smooth := columnPhase_smooth e hs t
  weight := w
  integrable := hw

def planeAmplitude (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : Arg (Variables m) d → ℂ :=
  let hf : ContDiff ℝ ∞ (Canonical.incident S) :=
    (Canonical.translated_smooth hs).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let τ := ContinuousLinearMap.fst ℝ ℝ (Canonical.Point d)
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (unpack e)
  Bilinear.symbol hf hc ha τ ∘ L

theorem plane_exact (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (t : ℝ) (h : ℝ) (hh : 0 < h) (ξ : Space d) (x : Variables m) :
    Canonical.column S t a h (unpack e (x,ξ)) =
      kernel (columnPhase e S t) (planeAmplitude e hs ha hc) h ξ x := by
  let hf : ContDiff ℝ ∞ (Canonical.incident S) :=
    (Canonical.translated_smooth hs).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let τ := ContinuousLinearMap.fst ℝ ℝ (Canonical.Point d)
  rw [Canonical.column,Canonical.plane_eq,kernel,columnPhase,phase_unit]
  exact congrArg (Bilinear.oscillation h (Canonical.phase S t (unpack e (x,ξ))) * ·)
    (Bilinear.exact_symbol hf hc ha τ (h,unpack e (x,ξ)) hh).symm

theorem plane_support (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (t : ℝ) (hw : ∀ h v, Integrable (w h v))
    (hO : ∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, ∀ h ξ y, a ((h,unpack e (x,ξ)),y) = 0) :
    (planePatch e hs t O hw).CompactPiece (planeAmplitude e hs ha hc) := by
  obtain ⟨K,hK,hc',hv⟩ := hO
  let hf : ContDiff ℝ ∞ (Canonical.incident S) :=
    (Canonical.translated_smooth hs).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let τ := ContinuousLinearMap.fst ℝ ℝ (Canonical.Point d)
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (unpack e)
  refine ⟨(Bilinear.smooth_symbol hf hc ha τ).comp L.contDiff,
    (Bilinear.compact_symbol hf hc ha τ).comp_homeomorph L.toHomeomorph,K,hK,hc',?_⟩
  intro p hp
  exact Bilinear.supported hf hc ha τ (L p) (hv p.2.1 hp p.1 p.2.2)

variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {θ : Offset d}
    {ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)}

def planePiece (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (t : ℝ) (hw : ∀ h v, Integrable (w h v))
    (hO : ∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, ∀ h ξ y, a ((h,unpack e (x,ξ)),y) = 0)
    (had : (planePatch e hs t O hw).Admits D θ ops)
    (T : Polar.Map (Angular.Physical d) Y)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : lattice d, ∀ v,
      inner ℂ v (Polar.fourier T h (Toroidal.e () n)) =
        ∫ x, w h v x * Canonical.column S t a h (unpack e (x,point θ h n))) : Piece D θ ops where
  C := planePatch e hs t O hw
  admissible := had
  a := planeAmplitude e hs ha hc
  supported := plane_support e hs ha hc t hw hO
  T := T
  column := by
    filter_upwards [ht,self_mem_nhdsWithin] with h ht (hh : 0 < h)
    intro n v
    rw [ht]
    apply integral_congr_ae
    filter_upwards with x
    rw [plane_exact e hs ha hc t h hh]
    rfl

end BerryTabor.PhaseShift
