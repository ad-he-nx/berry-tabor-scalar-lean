module

public import BerryTabor.FoliationCover

@[expose] public section


/-! # A regular foliation with possibly overlapping local action charts -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}

structure Foliation (μ : Measure X) (W : Set X) (ι : Type*) (b d : ℕ) where
  chart : ℕ → Point b → X
  cover : ∀ x, ∃ i y, chart i y = x
  rel : X → X → Prop
  refl : ∀ x, rel x x
  O : ι → Set (Point d)
  U : ι → Set X
  π : ι → X → Point d
  measurableSet : ∀ j, MeasurableSet (U j)
  full : (⋃ j, U j) =ᵐ[μ] W
  measurable : ∀ j, Measurable (π j)
  projection : ∀ j, (μ.restrict (U j)).map (π j) = volume.restrict (O j)
  opened : ∀ j, IsOpen (O j)
  phase_open : ∀ i j, IsOpen (chart i ⁻¹' U j)
  inside : ∀ j, U j ⊆ W
  saturated : ∀ j x y, rel x y → (x ∈ U j ↔ y ∈ U j)
  invariant : ∀ j x y, rel x y → x ∈ U j → π j x = π j y
  coords : ∀ i j, ContDiffOn ℝ ∞ (π j ∘ chart i) (chart i ⁻¹' U j)
  closed : ∀ i j K, IsCompact K → K ⊆ O j →
    IsClosed (chart i ⁻¹' (U j ∩ π j ⁻¹' K))
  maps : ∀ j, MapsTo (π j) (U j) (O j)
  index : ι → ℕ
  anchor : ι → Point d → Point b
  smooth : ∀ j, ContDiffOn ℝ ∞ (anchor j) (O j)
  section_mem : ∀ j, MapsTo (chart (index j) ∘ anchor j) (O j) (U j)
  right_inv : ∀ j, LeftInvOn (π j) (chart (index j) ∘ anchor j) (O j)
  fiber : ∀ j x, x ∈ U j → rel x (chart (index j) (anchor j (π j x)))

namespace Foliation

variable {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b d)

theorem subcover :
    ∃ J : ℕ → ι, (⋃ j, A.U (J j)) = ⋃ j, A.U j := by
  choose L hL using fun i =>
    (HereditarilyLindelofSpace.isLindelof (⋃ j, A.chart i ⁻¹' A.U j)).indexed_countable_subcover
      (fun j => A.chart i ⁻¹' A.U j) (A.phase_open i) (Subset.refl _)
  refine ⟨fun j => L (Nat.unpair j).1 (Nat.unpair j).2,?_⟩
  refine Subset.antisymm (iUnion_subset fun k => subset_iUnion A.U (L (Nat.unpair k).1 (Nat.unpair k).2)) ?_
  intro x hx
  obtain ⟨i,y,rfl⟩ := A.cover x
  have hh : y ∈ ⋃ j, A.chart i ⁻¹' A.U j := by rw [← preimage_iUnion]; exact hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hL i hh)
  exact mem_iUnion.mpr ⟨Nat.pair i k,by simpa only [Nat.unpair_pair,mem_preimage] using hk⟩


def J (i : ℕ) := A.subcover.choose (Nat.unpair i).1

def cell (i : ℕ) : Set (Point d) :=
  (Shrinking.take (A.opened (A.J i))).B (Nat.unpair i).2

def tube (i : ℕ) (D : Set (Point d)) := A.U (A.J i) ∩ A.π (A.J i) ⁻¹' D

def previous (i : ℕ) := ⋃ j ∈ Finset.range i, A.tube j (closure (A.cell j))

def region (i : ℕ) := A.tube i (A.cell i) \ A.previous i

def sectionAt (i : ℕ) := A.chart (A.index (A.J i)) ∘ A.anchor (A.J i)

def base (i : ℕ) := A.cell i \ A.sectionAt i ⁻¹' A.previous i

theorem cell_open (i : ℕ) : IsOpen (A.cell i) :=
  (Shrinking.take (A.opened (A.J i))).opened _

theorem cell_compact (i : ℕ) : IsCompact (closure (A.cell i)) :=
  (Shrinking.take (A.opened (A.J i))).compact _

theorem cell_sub (i : ℕ) : closure (A.cell i) ⊆ A.O (A.J i) :=
  (Shrinking.take (A.opened (A.J i))).subset _

theorem cell_small (i : ℕ) : A.cell i ⊆ A.O (A.J i) :=
  subset_closure.trans (A.cell_sub i)


theorem tubes : (⋃ i, A.tube i (A.cell i)) = ⋃ j, A.U j := by
  refine Subset.antisymm (iUnion_subset fun k => inter_subset_left.trans (subset_iUnion A.U (A.J k))) ?_
  rw [← A.subcover.choose_spec]
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp
    ((Shrinking.take (A.opened (A.subcover.choose i))).cover (A.maps _ hi))
  have he (m : ℕ) (h : Nat.unpair m = (i,k)) : x ∈ A.tube m (A.cell m) := by
    let S (v : ℕ × ℕ) := x ∈ A.U (A.subcover.choose v.1) ∩
      A.π (A.subcover.choose v.1) ⁻¹' (Shrinking.take (A.opened (A.subcover.choose v.1))).B v.2
    change S (Nat.unpair m)
    rw [h]
    exact ⟨hi,hk⟩
  exact mem_iUnion.mpr ⟨Nat.pair i k,he _ (Nat.unpair_pair i k)⟩

end Foliation
end BerryTabor
