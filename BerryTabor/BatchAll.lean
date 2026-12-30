module

public import BerryTabor.BatchPrevalent
public import BerryTabor.ConcentrationLine
public import BerryTabor.RareExhaustion

@[expose] public section


/-! # Simultaneous laws on all finite disjoint rational box families

The countable intersection is fixed before the Hamiltonian is known.
The selected family, signs, energy window, test and lattice shift can all
be chosen after the draw.
-/
noncomputable section
namespace BerryTabor.Batch
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core partial₀)

variable {m d n : ℕ}

def All (H : Point d → ℝ) :=
  ∀ (m : ℕ) (L : ℚ) (F : Fin m → Frame d), 0 < L → (∀ i, (F i).rational) →
    Pairwise (fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) →
      Simultaneous (fun i => H ∘ (F i).chart L)

theorem prevalent_all (n : ℕ) :
    Prevalent Cube.translate (fun H : FunctionSpace (n+2) => All H.val) := by
  let I := Σ m : ℕ, ℚ × (Fin m → RationalFrame (n+2))
  let frames := fun z : I => fun i => (z.2.2 i).val
  let ok := fun z : I => 0 < z.2.1 ∧ Pairwise
    (fun i j => Disjoint (core (frames z i).lo z.2.1) (core (frames z j).lo z.2.1))
  have hs (z : {z : I // ok z}) :
      Prevalent Cube.translate (property (frames z.val) z.val.2.1) :=
    prevalent _ (by exact_mod_cast z.property.1) z.property.2
  obtain ⟨A,hA,hp,hk⟩ := Cube.prevalent_all hs
  refine ⟨A,hA,?_,hk⟩
  intro H hH m L F hL hf hd
  let z : I := ⟨m,L,fun i => ⟨F i,hf i⟩⟩
  exact hp H hH ⟨z,hL,hd⟩


def Good (H : Point d → ℝ) :=
  (∀ᵐ x ∂volume, Jets.Regular H x) ∧ All H

theorem good_prevalent (n : ℕ) :
    Prevalent Cube.translate (fun H : FunctionSpace (n+2) => Good H.val) :=
  Cube.prevalent_and (Cube.prevalent_regular (n+2)) (prevalent_all n)

lemma Good.nonzero {H : Point (n+2) → ℝ} (h : Good H) :
    ∀ᵐ x ∂volume, partial₀ H x ≠ 0 := by
  have ha : Pi.single (0 : Fin (n+2)) (1 : ℝ) = Rare.Box.axis (n+2) := by
    ext i
    rw [Pi.single_apply]
    have he : i = 0 ↔ i.val = 0 := Fin.ext_iff
    simp only [Rare.Box.axis,he]
  filter_upwards [h.1] with x hx
  unfold partial₀
  rw [← ha]
  exact hx.1 0

end BerryTabor.Batch

