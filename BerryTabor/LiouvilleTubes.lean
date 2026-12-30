module

public import BerryTabor.Liouville

@[expose] public section


/-! # Refinement by tubes with sections in a common ambient parametrization -/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

namespace Parametrization
variable (b X) [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]

def family : ℕ → Parametrization b X := (cover b X).choose

omit [MeasurableSpace X] in
theorem covers (x : X) : ∃ i, x ∈ (family b X i).image := (cover b X).choose_spec x

end Parametrization

namespace Liouville
variable [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    (A : Liouville μ W ι b d)

open Parametrization (family covers)

def localSlice (j : ι × X) :
    Slice (family b X) (A.π j.1) (A.U j.1) (A.O j.1) j.2 :=
  (exists_slice _ _ _ _ _ (covers b X) (A.opened _) (A.base _) (A.maps _)
    (A.submersion j.1 j.2)).some

def tube (j : ι × X) := A.U j.1 ∩ A.π j.1 ⁻¹' (A.localSlice j).D

theorem tube_open (j : ι × X) : IsOpen (A.tube j) :=
  (A.smooth j.1).continuousOn.isOpen_inter_preimage (A.opened j.1) (A.localSlice j).opened

theorem tubes : (⋃ j, A.tube j) = ⋃ j, A.U j := by
  refine Subset.antisymm (iUnion_subset fun j => inter_subset_left.trans (subset_iUnion _ _)) ?_
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨(j,x),hj,(A.localSlice (j,x)).center hj⟩


theorem volume_tube (j : ι × X) :
    (μ.restrict (A.tube j)).map (A.π j.1) = volume.restrict (A.localSlice j).D := by
  have hd := (A.localSlice j).opened.measurableSet
  rw [tube,inter_comm,← Measure.restrict_restrict (A.measurable _ hd),
    ← Measure.restrict_map (A.measurable _) hd,A.volume_eq,
    Measure.restrict_restrict hd,inter_eq_self_of_subset_left (A.localSlice j).sub]

theorem proper_tube (j : ι × X) {K : Set (Point d)} (hc : IsCompact K)
    (hs : K ⊆ (A.localSlice j).D) :
    IsCompact (A.tube j ∩ A.π j.1 ⁻¹' K) := by
  rw [tube,inter_assoc,← preimage_inter,inter_eq_self_of_subset_right hs]
  exact A.proper _ _ hc (hs.trans (A.localSlice j).sub)

theorem saturated (j : ι × X) {x y : X} (h : A.leaf x y) :
    x ∈ A.tube j ↔ y ∈ A.tube j := by
  obtain ⟨hu,he⟩ := A.along h j.1
  constructor
  · exact fun ⟨hx,hx'⟩ => ⟨hu.mp hx,by rwa [mem_preimage,← he hx]⟩
  · exact fun ⟨hy,hy'⟩ => ⟨hu.mpr hy,by rwa [mem_preimage,he (hu.mpr hy)]⟩

end Liouville
end BerryTabor
