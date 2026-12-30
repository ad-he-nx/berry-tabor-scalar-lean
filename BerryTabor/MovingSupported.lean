module

public import BerryTabor.MovingCorrected

@[expose] public section


/-! # Higher order corrections and variations supported in the action domain -/
noncomputable section
namespace BerryTabor.Batch.Moving
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)

variable {m d n : ℕ} (C : Correction (n+2)) {W : Set (Point (n+2))}

theorem localized (hW : IsOpen W) {F : Fin m → Frame (n+2)} {L : ℝ} (hL : 0 < L)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    (hw : ∀ i, core (F i).lo L ⊆ W) :
    Cube.Transverse W (fun H => Simultaneous (C.restrictTo F L H)) := by
  apply Cube.localize hW (K := ⋃ i, core (F i).lo L)
    (isCompact_iUnion (fun _ => isCompact_Icc)) (iUnion_subset hw)
    (prevalent C F hL hd) (measurable_property C F L)
  intro H G hp he
  apply hp.congr (C.restrict_smooth F L H) (C.restrict_smooth F L G)
  intro t k x hx
  have hh := he (mem_iUnion.mpr ⟨k,(F k).chart_inside hL hx⟩)
  exact congrArg (· + C.val (t*L) ((F k).chart L x)) hh

def On (W : Set (Point d)) (P : ℝ → Point d → ℝ) :=
  ∀ (m : ℕ) (L : ℚ) (F : Fin m → Frame d), 0 < L → (∀ i, (F i).rational) →
    Pairwise (fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) →
      (∀ i, core (F i).lo L ⊆ W) →
      Simultaneous (normalized F L P)


theorem supported_prevalent (hW : IsOpen W) :
    Prevalent (Cube.shiftOn W) (fun H =>
      (∀ᵐ x ∂volume.restrict W, Jets.Regular H.val x) ∧ On W (C.symbol H)) := by
  let I := Σ m : ℕ, ℚ × (Fin m → RationalFrame (n+2))
  let frames := fun z : I => fun i => (z.2.2 i).val
  let ok := fun z : I => 0 < z.2.1 ∧ Pairwise
    (fun i j => Disjoint (core (frames z i).lo z.2.1) (core (frames z j).lo z.2.1)) ∧
    ∀ i, core (frames z i).lo z.2.1 ⊆ W
  have hs (z : {z : I // ok z}) :
      Cube.Transverse W (fun H => Simultaneous (C.restrictTo (frames z.val) z.val.2.1 H)) :=
    localized C hW (by exact_mod_cast z.property.1) z.property.2.1 z.property.2.2
  obtain ⟨A,hA,hp,hk⟩ :=
    ((Cube.regular_on hW).and (Cube.Transverse.all hs)).prevalent
  refine ⟨A,hA,fun H hH => ⟨(hp H hH).1,?_⟩,hk⟩
  intro m L F hL hf hd hw
  let z : I := ⟨m,L,fun i => ⟨F i,hf i⟩⟩
  exact (hp H hH).2 ⟨z,hL,hd,hw⟩

lemma partial_nonzero {H : Point (n+2) → ℝ}
    (h : ∀ᵐ x ∂volume.restrict W, Jets.Regular H x) :
    ∀ᵐ x ∂volume.restrict W, partial₀ H x ≠ 0 := by
  have ha : Pi.single (0 : Fin (n+2)) (1 : ℝ) = Rare.Box.axis (n+2) := by
    ext i
    rw [Pi.single_apply]
    have he : i = 0 ↔ i.val = 0 := Fin.ext_iff
    simp only [Rare.Box.axis,he]
  filter_upwards [h] with x hx
  unfold partial₀
  rw [← ha]
  exact hx.1 0

end BerryTabor.Batch.Moving

