module

public import BerryTabor.RephaseOriginalHessian

@[expose] public section


/-! # Local finiteness of configuration volume in a density atlas -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff ENNReal NNReal
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}

theorem CotangentAtlas.locallyFinite (P : CotangentAtlas m d X I) :
    IsLocallyFiniteMeasure m := by
  constructor
  intro u
  obtain ⟨i,hi⟩ := P.cover u
  let C := P.chart i
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (C.e.open_target.mem_nhds (C.e.map_source hi))
  let K := closedBall (C.e u) r
  have hc : ContinuousOn C.w K := fun _ h =>
    (C.regular _ (hb h)).continuousAt.continuousWithinAt
  have he : IntegrableOn (fun x => C.w x ^ 2) K volume :=
    (hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hk : K ∈ 𝓝 (C.e u) := closedBall_mem_nhds _ hr
  refine ⟨C.e ⁻¹' K ∩ C.e.source,
    inter_mem ((C.e.continuousAt hi).preimage_mem_nhds hk) (C.e.open_source.mem_nhds hi),?_⟩
  rw [← C.dens_integral measurableSet_closedBall]
  simp_rw [C.dens_eq]
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
    he.aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)).mpr he)

theorem CotangentAtlas.finiteMeasure (P : CotangentAtlas m d X I) [CompactSpace M] :
    IsFiniteMeasure m := by
  let : IsLocallyFiniteMeasure m := P.locallyFinite
  exact ⟨isCompact_univ.measure_lt_top⟩

end BerryTabor.Canonical.Unity
