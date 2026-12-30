module

public import BerryTabor.RephaseProper
public import BerryTabor.RephaseNativeDomain

@[expose] public section


/-! # Openness of the lifted regular region and continuity of its action projection -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)}
    [TopologicalSpace X] [ChartedSpace (Space b) X]

namespace ActionCoordinates
variable (A : ActionCoordinates P D)

omit [TopologicalSpace X] [ChartedSpace (Space b) X] in
theorem native_of_read {i : I} {x : X} (hi : x ∈ P.domain i) (hx : x ∈ range A.phase) :
    P.read i x ∈ A.nativeDomain i :=
  ⟨P.read_maps i hi,by rw [mem_preimage,P.read_back i hi]; exact hx⟩

theorem range_open (h : P.Smooth b) : IsOpen (range A.phase) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,hi⟩ := P.cover (P.project x)
  have hc : ContinuousAt (P.read i) x := (h.chart i).continuousAt hi
  filter_upwards [(h.domain_open i).eventually_mem hi,
    hc.eventually ((A.native_open i).eventually_mem (A.native_of_read hi hx))] with y hy hv
  have he := hv.2
  rwa [mem_preimage,P.read_back i hy] at he

theorem action_continuous (h : P.Smooth b) : ContinuousOn A.action (range A.phase) := by
  intro x hx
  obtain ⟨i,hi⟩ := P.cover (P.project x)
  have hc : ContinuousAt (P.read i) x := (h.chart i).continuousAt hi
  have hn := (A.inverse_native (A.native_of_read hi hx)).1.continuousAt
  have ht := (coord d).continuous.continuousAt.comp (hn.comp hc)
  apply ContinuousAt.continuousWithinAt
  apply ht.congr_of_eventuallyEq
  filter_upwards [(h.domain_open i).eventually_mem hi] with y hy
  rw [action,Function.comp_apply,Function.comp_apply,nativeAction,P.read_back i hy]

theorem tube_open (h : P.Smooth b) {K : Set (E d)} (hk : IsOpen K) : IsOpen (A.tube K) := by
  rw [A.tube_action]
  exact (A.action_continuous h).isOpen_inter_preimage (A.range_open h)
    ((coord d).toHomeomorph.isOpenMap _ hk)

theorem action_measurable [MeasurableSpace X] [BorelSpace X] (h : P.Smooth b) :
    Measurable A.action := by
  classical
  have he : (range A.phase).piecewise A.action (fun _ => 0) = A.action := by
    funext x
    by_cases hx : x ∈ range A.phase
    · exact piecewise_eq_of_mem _ _ _ hx
    rw [piecewise_eq_of_notMem _ _ _ hx,A.action_outside hx]
  rw [← he]
  exact (A.action_continuous h).measurable_piecewise continuous_const.continuousOn
    (A.range_open h).measurableSet

end ActionCoordinates
end BerryTabor.Canonical.Unity
