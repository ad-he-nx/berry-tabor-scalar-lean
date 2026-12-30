module

public import BerryTabor.RephaseTileInsert

@[expose] public section


/-! # The interior measuring patch has compact closure in the ellipticity region -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


theorem supported : closure T.V ⊆ tsupport T.ρ.val := by
  apply closure_mono
  intro x hx
  rw [Function.mem_support,T.one _ hx]
  exact one_ne_zero

theorem compact_closure : IsCompact (closure T.V) :=
  T.ρ.compact.of_isClosed_subset isClosed_closure T.supported

theorem closure_inside : closure T.V ⊆ T.O := T.supported.trans T.inner

theorem nonempty {x : M} (hx : x ∈ T.image) : T.O.Nonempty :=
  ⟨_,T.inside hx.2⟩


end Tile
end BerryTabor.Canonical.Unity

