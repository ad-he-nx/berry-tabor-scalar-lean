module

public import BerryTabor.RephaseTileLift

@[expose] public section


/-! # Measure-preserving coordinates in a cell -/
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


theorem rep_preserving (o : Rare.Box.Point d) :
    MeasurePreserving (rep o) volume (volume.restrict (cell o)) := by
  refine ⟨measurable_rep _,?_⟩
  have he := (cell_preserving o).map_eq
  rw [← he,Measure.map_map (measurable_rep _) torus_continuous.measurable]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [ae_restrict_mem (cell_measurable o)] with x hx
  exact rep_torus hx

theorem rep_measure :
    MeasurePreserving (rep T.o) (volume.restrict T.domain) (volume.restrict T.V) := by
  have h := (rep_preserving T.o).restrict_preimage T.inner_open.measurableSet
  rwa [show rep T.o ⁻¹' T.V = T.domain from Set.ext fun _ => T.rep_mem_iff,
    Measure.restrict_restrict T.inner_open.measurableSet,
    inter_eq_self_of_subset_left T.cell_inside] at h

def amplitude := T.domain.indicator ((P.chart T.i).w ∘ rep T.o)

theorem amp_eq {t : Angle d} (ht : t ∈ T.domain) :
    T.amplitude t = (P.chart T.i).w (rep T.o t) := indicator_of_mem ht _

theorem amp_measurable : Measurable T.amplitude :=
  ((P.chart T.i).b_measurable.comp (measurable_rep _)).indicator T.open_domain.measurableSet

theorem amp_continuous : ContinuousOn T.amplitude T.domain :=
  (((show ContinuousOn (P.chart T.i).w (P.chart T.i).e.target from
    fun _ h => ((P.chart T.i).regular _ h).continuousAt.continuousWithinAt).comp
      T.rep_continuous (fun _ ht => T.target (T.rep_mem_iff.mpr ht)))).congr (fun _ => T.amp_eq)


end Tile
end BerryTabor.Canonical.Unity

