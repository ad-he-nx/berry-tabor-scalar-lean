module

public import BerryTabor.RephaseMeasureLocal

@[expose] public section


/-! # Equality of physical and action volume on every measurable regular set -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Toroidal.FourierLocal
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)} (A : ActionCoordinates P D)
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (h : P.Smooth b) (hv : P.PhaseVolume μ) {S : Set X}

include h hv in
theorem measure_cover (s : Finset I) (hm : MeasurableSet S) (hs : S ⊆ range A.phase)
    (hu : ∀ x ∈ S, ∃ i ∈ s, x ∈ P.domain i) : μ S = volume (A.liftedSet S) := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty =>
    have he : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,hi,-⟩ := hu x hx
      exact Finset.notMem_empty i hi
    simp [he,liftedSet]
  | @insert i s hi ih =>
    let U := S ∩ P.domain i
    let V := S \ P.domain i
    have hu' : U ⊆ S := inter_subset_left
    have hv' : V ⊆ S := sdiff_subset
    have he : S = U ∪ V := by unfold U V; grind
    have hd : Disjoint U V := Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
    have hU : MeasurableSet U := hm.inter (h.domain_open i).measurableSet
    have hV : MeasurableSet V := hm.diff (h.domain_open i).measurableSet
    have hmU := A.measure_chart h hv hU (hu'.trans hs) (i := i) inter_subset_right
    have hmV : μ V = volume (A.liftedSet V) := by
      apply ih hV (hv'.trans hs)
      intro x hx
      obtain ⟨j,hj,hj'⟩ := hu x (hv' hx)
      have hn : j ≠ i := by rintro rfl; exact hx.2 hj'
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left hn,hj'⟩
    rw [he,measure_union hd hV,A.lifted_union,measure_union (A.lifted_disjoint hd)
      (A.lifted_measurable h hV),hmU,hmV]

include h hv in
theorem measure [CompactSpace M] (hm : MeasurableSet S) (hs : S ⊆ range A.phase) :
    μ S = volume (A.liftedSet S) := by
  obtain ⟨s,hu⟩ := isCompact_univ.elim_finite_subcover (fun i => (P.chart i).e.source)
    (fun i => (P.chart i).e.open_source) (fun u _ => mem_iUnion.mpr (P.cover u))
  apply A.measure_cover h hv s hm hs
  intro x _
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hu (mem_univ (P.project x)))
  obtain ⟨hi,hx⟩ := mem_iUnion.mp hi
  exact ⟨i,hi,hx⟩

end BerryTabor.Canonical.Unity.ActionCoordinates
