module

public import BerryTabor.RephaseIntrinsicCharts

@[expose] public section


/-! # The smooth phase manifold determined by cotangent coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff ENNReal NNReal
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace CotangentAtlas
open scoped RealInnerProductSpace
variable {i j : I} {w : E d × E d}

/-- The carrier of the intrinsic cotangent manifold. -/
def Total (_P : CotangentAtlas m d X I) := X

variable (P : CotangentAtlas m d X I)

/-- The given physical atlas regarded on its intrinsic smooth manifold. -/
def bundle : CotangentAtlas m d P.Total I := P

instance : TopologicalSpace P.Total := P.bundle.chartCore.toTopologicalSpace

instance : ChartedSpace (Space (d+d)) P.Total := P.bundle.chartCore.toChartedSpace

instance : MeasurableSpace P.Total := borel P.Total

instance : BorelSpace P.Total := ⟨rfl⟩

def nativeChart (i : I) : OpenPartialHomeomorph P.Total (Space (d+d)) :=
  P.bundle.chartCore.openPartialHomeomorph (P.bundle.localCoordinates i) (mem_range_self _)

theorem nativeChart_mem (i : I) : P.nativeChart i ∈ atlas (Space (d+d)) P.Total := by
  apply mem_iUnion.mpr
  exact ⟨P.bundle.localCoordinates i,mem_iUnion.mpr ⟨mem_range_self _,rfl⟩⟩

theorem nativeChart_all {e : OpenPartialHomeomorph P.Total (Space (d+d))}
    (he : e ∈ atlas (Space (d+d)) P.Total) : ∃ i, P.nativeChart i = e := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp he
  obtain ⟨hc,heq⟩ := mem_iUnion.mp ha
  change e = P.bundle.chartCore.openPartialHomeomorph a hc at heq
  change a ∈ range P.bundle.localCoordinates at hc
  obtain ⟨i,rfl⟩ := hc
  subst e
  exact ⟨i,rfl⟩

instance : IsManifold 𝓘(ℝ,Space (d+d)) ∞ P.Total := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i,rfl⟩ := P.nativeChart_all he
  obtain ⟨j,rfl⟩ := P.nativeChart_all he'
  intro x hx
  exact P.bundle.local_smooth i j x hx.1 |>.mono inter_subset_left

end CotangentAtlas
end BerryTabor.Canonical.Unity
