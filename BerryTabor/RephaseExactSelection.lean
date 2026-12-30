module

public import BerryTabor.RephaseCoordinates

@[expose] public section


/-! # Restricting the calibrated selection to exactly the action range -/
noncomputable section
namespace BerryTabor.Liouville.Coordinates
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Canonical Canonical.Unity Canonical.Unity.ActionCoordinates Canonical.Calibration
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {L : Liouville μ W ι b d}
    {P : CotangentAtlas m d X I} {j : ι} (F : L.Coordinates P j)
    [CompactSpace M] [NeZero d] {J : Type} [Fintype J] (R : Rack P J)

def exactSelection : Canonical.Unity.Selection (F.A.configured R)
    (coord d ⁻¹' L.O j) (coord d ⁻¹' L.O j) where
  choice := (F.selection R).choice
  primitive := (F.selection R).primitive
  V := coord d ⁻¹' L.O j
  opened := (L.base j).preimage (coord d).continuous
  collar := Subset.rfl
  inside := Subset.rfl
  small := F.closure_subset
  compact := F.compact
  n := (F.selection R).n
  parts := (F.selection R).parts
  angular x hx := (F.selection R).angular x (subset_closure ((F.selection R).collar hx))

theorem exactSelection_V : (F.exactSelection R).V = coord d ⁻¹' L.O j := rfl

end BerryTabor.Liouville.Coordinates
