module

public import BerryTabor.FoliationAtlas

@[expose] public section


/-! # Closed tubes from compact angle fibers -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace ActionPartition
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d : ℕ} {ι T : Type*} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {W : Set X} {μ : Measure X} {ν : Measure T}

namespace ActionPartition

variable {U : Set X} {O : Set (Point d)} (e : U ≃ₜ (O × T))

theorem first_homeomorph (x : U) : first e.toMeasurableEquiv x.val = (e x).1.val :=
  first_apply e.toMeasurableEquiv x

theorem first_maps : MapsTo (first e.toMeasurableEquiv) U O := by
  intro x hx
  rw [first_homeomorph e (⟨x,hx⟩ : U)]
  exact (e ⟨x,hx⟩).1.property

theorem compact_tube [CompactSpace T] {K : Set (Point d)}
    (hk : IsCompact K) (hK : K ⊆ O) : IsCompact (U ∩ first e.toMeasurableEquiv ⁻¹' K) := by
  let S := (Subtype.val : O → Point d) ⁻¹' K
  have hc : IsCompact S := by
    rw [IsEmbedding.subtypeVal.isCompact_iff,show (Subtype.val : O → Point d) '' S = K from ?_]
    · exact hk
    exact Subset.antisymm (image_preimage_subset _ _) fun x hx => ⟨⟨x,hK hx⟩,hx,rfl⟩

  have hh := (hc.prod (isCompact_univ (X := T))).image
    (continuous_subtype_val.comp e.continuous_symm)
  convert hh using 1
  apply Subset.antisymm
  · intro x hx
    let y : U := ⟨x,hx.1⟩
    refine ⟨e y,⟨?_,mem_univ _⟩,?_⟩
    · change (e y).1.val ∈ K
      rw [← first_homeomorph]
      exact hx.2
    · simp [y]
  · rintro z ⟨y,hy,rfl⟩
    refine ⟨(e.symm y).property,?_⟩
    change first e.toMeasurableEquiv (e.symm y).val ∈ K
    rw [first_homeomorph,e.apply_symm_apply]
    exact hy.1

end ActionPartition
end BerryTabor
