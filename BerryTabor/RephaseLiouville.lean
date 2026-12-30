module

public import BerryTabor.RephaseMeasureAction
public import BerryTabor.RephaseSubmersion
public import BerryTabor.RephaseRegular
public import BerryTabor.RephaseExactSelection

@[expose] public section


/-!
# Measured Liouville fibration and calibrated action collars

The inputs are a smooth cotangent atlas in the phase manifold with
ordinary volume in the position-momentum coordinates, and a full set of
saturated, injective symplectic action-angle parametrizations. We choose
the origins of the action boxes by integrating the physical tautological
form. The resulting charts have compactly contained action balls, proper
submersions, normalized measure, and canonical angular changes.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {ι : Type*}
    [TopologicalSpace X] [ChartedSpace (Space (d+d)) X]
    [IsManifold 𝓘(ℝ,Space (d+d)) ∞ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {W : Set X}
    (T : TorusCover μ W P ι) (h : P.Smooth (d+d)) (hv : P.PhaseVolume μ) [CompactSpace M]

def liouville : Liouville μ W T.Index (d+d) d where
  U j := (T.block j).U
  O j := (T.block j).O
  π j := (T.block j).A.action
  opened j := (T.block j).A.tube_open h (T.block j).opened
  base j := (T.block j).base
  inside j := (T.project j).trans (T.inside _)
  full := by rw [T.covered]; exact T.full
  maps j := (T.block j).maps
  measurable j := (T.block j).A.action_measurable h
  volume_eq j := (T.block j).volume_eq h hv
  submersion j _ hx := (T.block j).A.submersion h (Bilinear.split d) ((image_subset_range _ _) hx)
  proper j := (T.block j).proper h
  overlap j k _ _ hx hy he hk := (T.block j).law (T.same j k) hx hy he hk

def coordinates (j : T.Index) : (T.liouville h hv).Coordinates P j where
  D := ball (T.block j).center (T.block j).radius
  A := (T.block j).A
  covers _ hx := (image_subset_range _ _) hx
  inside u hu := by
    change u.val.2 ∈ coord d ⁻¹' (T.block j).O at hu
    rw [(T.block j).preimage] at hu
    exact ⟨u,hu,rfl⟩
  action u _ := (T.block j).A.action_phase u
  convex := convex_ball _ _
  closure_subset := by
    change closure (coord d ⁻¹' (T.block j).O) ⊆ _
    rw [(T.block j).preimage]
    exact (T.block j).room
  compact := by
    change IsCompact (closure (coord d ⁻¹' (T.block j).O))
    rw [(T.block j).preimage]
    exact (T.block j).compact
  x₀ := 0
  J₀ := (T.block j).center
  member := mem_ball_self (T.block j).pos
  normalized := (T.block j).normalized

theorem lifted : (T.liouville h hv).LiftedChanges :=
  Liouville.Coordinates.lifted (T.coordinates h hv)

theorem affine : (T.liouville h hv).Affine := (T.lifted h hv).affine

end BerryTabor.Canonical.Unity.TorusCover
