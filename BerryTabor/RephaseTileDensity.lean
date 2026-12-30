module

public import BerryTabor.RephaseTileRep

@[expose] public section


/-! # The volume identity on the angular measuring patch -/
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


theorem density [BorelSpace M] :
    MeasurePreserving T.fromChart
      (volume.withDensity fun t => (ampSquare T.amplitude t : ℝ≥0∞)) (m.restrict T.image) := by
  let C := P.chart T.i
  let D (x : E d) := (ampSquare C.w x : ℝ≥0∞)
  have he : (fun t => (ampSquare T.amplitude t : ℝ≥0∞)) =
      T.domain.indicator (D ∘ rep T.o) := by
    funext t
    by_cases h : t ∈ T.domain
    · rw [indicator_of_mem h]; simp only [Function.comp_apply,D,ampSquare,T.amp_eq h,C]
    rw [indicator_of_notMem h]
    simp [amplitude,ampSquare,h]
    rfl
  have hD : Measurable D := C.forward.measurable_sq.coe_nnreal_ennreal
  have hf : ((volume.restrict T.domain).withDensity (D ∘ rep T.o)).map (rep T.o) =
      (volume.restrict T.V).withDensity D := by
    ext1 s hs
    rw [Measure.map_apply (measurable_rep _) hs,withDensity_apply _ ((measurable_rep _) hs),
      withDensity_apply _ hs, Function.comp_def D (rep T.o),← setLIntegral_map hs hD (measurable_rep _),T.rep_measure.map_eq]
  refine ⟨C.inverse_measurable.comp (measurable_rep _),?_⟩
  rw [fromChart,he,withDensity_indicator T.open_domain.measurableSet,
    ← Measure.map_map C.inverse_measurable (measurable_rep _),hf,
    ← restrict_withDensity T.inner_open.measurableSet]
  change ((volume.withDensity fun x => (ampSquare C.w x : ℝ≥0∞)).restrict T.V).map C.e.symm = _
  rw [← C.density,Measure.restrict_map C.measurable T.inner_open.measurableSet,
    Measure.restrict_restrict (C.measurable T.inner_open.measurableSet),
    inter_comm,Measure.map_map C.inverse_measurable C.measurable]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [ae_restrict_mem T.open_image.measurableSet] with x hx
  exact C.e.left_inv hx.1


end Tile
end BerryTabor.Canonical.Unity

