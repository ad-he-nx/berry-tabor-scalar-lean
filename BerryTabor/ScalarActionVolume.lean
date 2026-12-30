module

public import BerryTabor.ScalarProfile

@[expose] public section


/-! # Phase volume projects to ordinary action volume on each unrecentered chart -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    (T : TorusCover μ W P ι)
open Rare.Box (Point)

open Calibration Maslov Maslov.Geometry

omit [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] in
theorem domain_open (i : ι) : IsOpen (T.Domain i) :=
  (coord (n+2)).toHomeomorph.isOpenMap _ (T.A i).opened

omit [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] in
theorem action_mem {i : ι} {x : X} (hx : x ∈ range (T.A i).phase) :
    (T.A i).action x ∈ T.Domain i := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨_,u.property.2,((T.A i).action_phase _).symm⟩

variable [BorelSpace X] [CompactSpace M] (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)

include h hv in
theorem action_volume (i : ι) :
    (μ.restrict (range (T.A i).phase)).map (T.A i).action = volume.restrict (T.Domain i) := by
  let A := T.A i
  let L := coord (n+2)
  change (μ.restrict (range A.phase)).map A.action = _
  ext K hk
  have hm := A.action_measurable h
  have he : A.action ⁻¹' K ∩ range A.phase = A.tube (L ⁻¹' (K ∩ T.Domain i)) := by
    rw [A.tube_action,Set.image_preimage_eq _ L.surjective]
    ext x
    exact ⟨fun hx => ⟨hx.2,hx.1,T.action_mem hx.2⟩,fun hx => ⟨hx.2.1,hx.1⟩⟩
  have hs : L ⁻¹' (K ∩ T.Domain i) ⊆ T.D i :=
    (preimage_mono inter_subset_right).trans (Set.preimage_image_eq _ L.injective).subset
  have hk' := hk.inter (T.domain_open i).measurableSet
  have ht := (hk.preimage hm).inter (A.range_open h).measurableSet
  rw [Measure.map_apply hm hk,Measure.restrict_apply (hk.preimage hm),Measure.restrict_apply hk,
    A.measure h hv ht inter_subset_right,he,A.lifted_tube hs,Measure.volume_eq_prod,
    Measure.prod_prod,ActionBall.volume_cell,one_mul]
  exact (PiLp.volume_preserving_ofLp (Fin (n+2))).measure_preimage hk'.nullMeasurableSet

end BerryTabor.Canonical.Unity.TorusCover
