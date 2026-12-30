module

public import BerryTabor.RephaseActions

@[expose] public section


/-!
# Affineness from regular physical coordinates

For ordinary local action parametrizations into the physical cotangent
atlas, both the existence of canonical lifts on overlaps and their integer
winding follow from the cotangent chart equations.
-/
noncomputable section
namespace BerryTabor.Liouville
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Canonical Canonical.Unity Canonical.Unity.ActionCoordinates Canonical.Calibration
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {L : Liouville μ W ι b d}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    {A : ActionCoordinates P D} {B : ActionCoordinates P D'} {j k : ι} {x : X}

theorem RegularCoordinates.lifted (h : L.RegularCoordinates P) : L.LiftedChanges := by
  intro j k x hj hk
  obtain ⟨D,A,hA,ha⟩ := h j x hj
  obtain ⟨D',B,hB,hb⟩ := h k x hk
  obtain ⟨u,hu⟩ := hA.covers x hj ha
  obtain ⟨v,hv⟩ := hB.covers x hk hb
  have hs := hA.saturates hB
  refine ⟨A.newAction B,?_,?_⟩
  · rw [hA.action_value hu]
    exact torus_lift hs (hu.trans hv.symm)
  filter_upwards [hA.near hj ha,hB.near hk hb] with y hy hy'
  obtain ⟨w,hw⟩ := hy
  obtain ⟨z,hz⟩ := hy'
  rw [hA.action_value hw,action_at hs (hw.trans hz.symm),← hz,hB.action]

theorem RegularCoordinates.affine (h : L.RegularCoordinates P) : L.Affine := h.lifted.affine

end BerryTabor.Liouville
