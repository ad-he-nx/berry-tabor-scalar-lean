module

public import BerryTabor.SelectionVolume
public import BerryTabor.RareAtlas

@[expose] public section


/-! # Exhaustion of the physical band by regular action boxes -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Probe
open scoped ContDiff
open Rare.Box (Point core partial₀)

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}

theorem select_regular (ho : ∀ j, IsOpen (O j))
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hr : ∀ j, ∀ᵐ x ∂volume.restrict (O j), Jets.Regular (f j) x)
    (hp : V.Projects O f) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Selection V O f, V.mass - B.density.volumeOn V.a V.b ≤ ε := by
  have hn := fun j => Batch.Moving.partial_nonzero (hr j)
  have he := hp.total hf hn
  have ht : (∑' j, volume (interiorAction V O f j)) ≠ ⊤ := by
    rw [← he]
    exact measure_ne_top _ _
  have hopp (j) : IsOpen (interiorAction V O f j) :=
    (ho j).inter (isOpen_Ioo.preimage (hf j).continuous)
  have hg (j) : Continuous (partial₀ (f j)) :=
    ((hf j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hsub (j) : volume.restrict (interiorAction V O f j) ≤ volume.restrict (O j) :=
    Measure.restrict_mono inter_subset_left le_rfl
  obtain ⟨m,L,κ,F,hL,hF,hs,hd,hsg,hg',hm⟩ := Batch.exhaust_atlas
    (good := fun j => Jets.Patch (f j)) hopp ht hg (fun j => ae_mono (hsub j) (hn j))
    (fun _ _ _ h h' => h'.mono h)
    (fun j => ae_mono (hsub j) ((hr j).mono fun _ hx => Jets.patch_nhds (hf j) hx)) hε
  let B : Selection V O f := ⟨m,L,κ,F,hL,hF,hs,hd,hsg,hg'⟩
  refine ⟨B,?_⟩
  rw [B.volumeOn hf,PhaseBand.mass,measureReal_def,he]
  exact hm.le

end BerryTabor
