module

public import BerryTabor.RephaseAffine
public import BerryTabor.UnityPeriods

@[expose] public section


/-!
# Physical action charts extending over the compact action closures

A single choice of amplitude panels per original chart works over
every smaller slice and every compact energy window. The larger domain
records the usual extension of a regular action chart past its closure.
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
    {P : CotangentAtlas m d X I} {j : ι}

structure Coordinates (L : Liouville μ W ι b d) (P : CotangentAtlas m d X I) (j : ι) where
  D : Set (E d)
  A : ActionCoordinates P D
  covers : ∀ y ∈ L.U j, ∃ u, A.phase u = y
  inside : ∀ u, u.val.2 ∈ coord d ⁻¹' L.O j → A.phase u ∈ L.U j
  action : ∀ u, A.phase u ∈ L.U j → L.π j (A.phase u) = coord d u.val.2
  convex : Convex ℝ D
  closure_subset : closure (coord d ⁻¹' L.O j) ⊆ D
  compact : IsCompact (closure (coord d ⁻¹' L.O j))
  x₀ : E d
  J₀ : E d
  member : J₀ ∈ D
  normalized : A.Normalized x₀ J₀

namespace Coordinates
variable (F : L.Coordinates P j)

theorem subset : coord d ⁻¹' L.O j ⊆ F.D := subset_closure.trans F.closure_subset

variable [CompactSpace M] [NeZero d] {J : Type} [Fintype J] (R : Rack P J)

def selection :
    Canonical.Unity.Selection (F.A.configured R) (closure (coord d ⁻¹' L.O j)) F.D :=
  (F.A.selection R F.convex F.member F.normalized F.compact F.closure_subset Subset.rfl).some

theorem selected : coord d ⁻¹' L.O j ⊆ (F.selection R).V :=
  subset_closure.trans (F.selection R).collar

end Coordinates
end BerryTabor.Liouville
