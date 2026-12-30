module

public import BerryTabor.FoliationCells

@[expose] public section


/-! # The discarded action boundaries have zero phase volume -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Foliation

variable {ι : Type*} [Nonempty ι] (A : Foliation μ W ι b d)


theorem projection_to (i : ℕ) {D : Set (Point d)} (hd : MeasurableSet D)
    (hs : D ⊆ A.O (A.J i)) :
    μ (A.tube i D) = volume D := by
  rw [tube,inter_comm,← Measure.restrict_apply (A.measurable _ hd),
    ← Measure.map_apply (A.measurable _) hd,A.projection,Measure.restrict_apply hd,
    inter_eq_self_of_subset_left hs]

theorem tube_boundary (i : ℕ) :
    ∀ᵐ x ∂μ, x ∈ A.tube i (closure (A.cell i)) → x ∈ A.tube i (A.cell i) := by
  have hn := A.projection_to i
    (isClosed_closure.measurableSet.diff (A.cell_open i).measurableSet)
    (sdiff_subset.trans (A.cell_sub i))
  have hz : volume (closure (A.cell i) \ A.cell i) = 0 :=
    (Shrinking.take (A.opened (A.J i))).null _
  rw [hz] at hn
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hn
  have h := not_imp.mp hx
  exact ⟨h.1.1,h.1.2,fun hx' => h.2 ⟨h.1.1,hx'⟩⟩

theorem region_cover : (⋃ i, A.region i) =ᵐ[μ] W := by
  have hc : (⋃ i, A.tube i (A.cell i)) =ᵐ[μ] W := by rw [A.tubes]; exact A.full
  refine EventuallyEqSet.trans ?_ hc
  filter_upwards [ae_all_iff.mpr A.tube_boundary] with x hx
  constructor
  · intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨i,hi.1⟩
  intro hm
  have he := mem_iUnion.mp hm
  refine mem_iUnion.mpr ⟨Nat.find he,Nat.find_spec he,?_⟩
  intro hprev
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hprev
  exact Nat.find_min he (Finset.mem_range.mp hj) (hx j hj')

theorem base_sub (i : ℕ) : A.base i ⊆ A.O (A.J i) :=
  sdiff_subset.trans (A.cell_small i)

theorem projection_base (i : ℕ) :
    (μ.restrict (A.region i)).map (A.π (A.J i)) = volume.restrict (A.base i) := by
  ext s hs
  rw [Measure.map_apply (A.measurable _) hs, Measure.restrict_apply (A.measurable _ hs),
    Measure.restrict_apply hs,A.region_eq,← A.projection_to i
      (hs.inter (A.base_open i).measurableSet) (inter_subset_right.trans (A.base_sub i))]
  simp only [tube,preimage_inter,inter_left_comm]


def partition : ActionPartition μ W A.base where
  U := A.region
  π i := A.π (A.J i)
  measurableSet i := by
    rw [A.region_eq]
    exact (A.measurableSet _).inter (A.measurable _ (A.base_open _).measurableSet)
  disjoint := A.disjoint
  cover := A.region_cover
  measurable _ := A.measurable _
  projection := A.projection_base

end Foliation
end BerryTabor
