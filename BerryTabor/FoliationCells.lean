module

public import BerryTabor.Foliation

@[expose] public section


/-! # Removing earlier closed tubes preserves saturation and openness in both spaces -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Foliation

variable {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b d)


theorem tube_sat (i : ℕ) (D : Set (Point d)) {x y : X} (h : A.rel x y) :
    x ∈ A.tube i D ↔ y ∈ A.tube i D := by
  have hh := A.saturated (A.J i) x y h
  by_cases hx : x ∈ A.U (A.J i)
  · simp [tube,hx,hh.mp hx,A.invariant _ _ _ h hx]
  simp [tube,hx,mt hh.mpr hx]

theorem prev_sat (i : ℕ) {x y : X} (h : A.rel x y) :
    x ∈ A.previous i ↔ y ∈ A.previous i := by
  simp only [previous,mem_iUnion]
  exact exists_congr fun j => exists_congr fun _ => A.tube_sat j _ h

theorem region_sat (i : ℕ) {x y : X} (h : A.rel x y) :
    x ∈ A.region i ↔ y ∈ A.region i :=
  and_congr (A.tube_sat _ _ h) (not_congr (A.prev_sat _ h))

theorem prev_closed (l i : ℕ) : IsClosed (A.chart l ⁻¹' A.previous i) := by
  simp only [previous,preimage_iUnion]
  exact (Finset.range i).finite_toSet.isClosed_biUnion fun j _ =>
    A.closed l _ _ (A.cell_compact j) (A.cell_sub j)

theorem base_open (i : ℕ) : IsOpen (A.base i) :=
  ((A.smooth (A.J i)).continuousOn.mono (A.cell_small i)).isOpen_inter_preimage
    (A.cell_open i) (A.prev_closed (A.index (A.J i)) i).isOpen_compl


theorem region_eq (i : ℕ) : A.region i = A.tube i (A.base i) := by
  ext x
  by_cases hx : x ∈ A.U (A.J i)
  · have hh := A.prev_sat i (A.fiber (A.J i) x hx)
    simp only [region,tube,base,sectionAt,Set.mem_sdiff,mem_inter_iff,mem_preimage,
      Function.comp_apply,hx,true_and,hh]
  simp [region,tube,hx]

theorem region_open (l i : ℕ) : IsOpen (A.chart l ⁻¹' A.region i) := by
  rw [A.region_eq]
  exact (A.coords l (A.J i)).continuousOn.isOpen_inter_preimage
    (A.phase_open l (A.J i)) (A.base_open i)

theorem disjoint : Pairwise fun i j => Disjoint (A.region i) (A.region j) := by
  have he (i j : ℕ) (h : i < j) : Disjoint (A.region i) (A.region j) := by
    refine disjoint_left.mpr fun x hx hy => hy.2 ?_
    exact mem_iUnion₂_of_mem (Finset.mem_range.mpr h) ⟨hx.1.1,subset_closure hx.1.2⟩
  intro i j h
  exact (lt_or_gt_of_ne h).elim (he i j) (fun h => (he j i h).symm)

end Foliation
end BerryTabor
