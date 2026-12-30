module

public import BerryTabor.FoliationPartition

@[expose] public section


/-! # From overlapping actions to the atlas of smooth leaf-constant variations -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Foliation

variable {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b d)


theorem region_subset (i : ℕ) : A.region i ⊆ A.U (A.J i) :=
  fun _ hx => hx.1.1

theorem region_maps (i : ℕ) : MapsTo (A.π (A.J i)) (A.region i) (A.base i) := by
  rw [A.region_eq]
  exact fun _ hx => hx.2

theorem region_closed (l i : ℕ) (K : Set (Point d)) (hc : IsCompact K)
    (hs : K ⊆ A.base i) : IsClosed (A.chart l ⁻¹' (A.region i ∩ A.π (A.J i) ⁻¹' K)) := by
  rw [A.region_eq, tube, inter_assoc, ← preimage_inter, inter_eq_self_of_subset_right hs]
  exact A.closed l _ K hc (hs.trans (A.base_sub i))

theorem section_region (i : ℕ) : MapsTo (A.sectionAt i) (A.base i) (A.region i) := by
  rw [A.region_eq]
  intro x hx
  have hh := A.base_sub i hx
  refine ⟨A.section_mem _ hh,?_⟩
  change A.π _ (A.chart _ (A.anchor _ x)) ∈ A.base i
  exact (A.right_inv _ hh).symm ▸ hx


def atlas : PhaseAtlas A.partition b where
  chart := A.chart
  cover := A.cover
  rel := A.rel
  refl := A.refl
  opened := A.base_open
  phase_open := A.region_open
  inside i := (A.region_subset i).trans (A.inside _)
  saturated _ _ _ h := A.region_sat _ h
  invariant i x y h hx := A.invariant _ x y h (A.region_subset i hx)
  coords l i := (A.coords l _).mono (preimage_mono (A.region_subset i))
  closed := A.region_closed
  maps := A.region_maps
  index i := A.index (A.J i)
  anchor i := A.anchor (A.J i)
  extension i := ⟨_,A.opened (A.J i),(closure_mono (show A.base i ⊆ A.cell i from sdiff_subset)).trans
    (A.cell_sub i),A.smooth _⟩
  section_mem := A.section_region
  right_inv i _ hx := A.right_inv _ (A.base_sub i hx)
  fiber i x hx := A.fiber _ x (A.region_subset i hx)

end Foliation
end BerryTabor
