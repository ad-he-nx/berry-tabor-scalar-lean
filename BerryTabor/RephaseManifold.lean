module

public import BerryTabor.RephaseBundle

@[expose] public section


/-! # The canonical smooth measured cotangent bundle -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff ENNReal NNReal
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}

namespace PositionAtlas
variable (F : PositionAtlas m d I)

abbrev Phase := F.atlas.Total
abbrev cotangent : CotangentAtlas m d F.Phase I := F.atlas.bundle

theorem smooth : F.cotangent.Smooth (d+d) := F.atlas.nativeSmooth

theorem projection : ContMDiff 𝓘(ℝ,Space (d+d)) 𝓘(ℝ,E d) ∞ F.cotangent.project :=
  F.smooth.projection

instance [Nonempty M] : Nonempty F.Phase :=
  inferInstanceAs (Nonempty (M × E d))

variable [CompactSpace M]

def phaseVolume : Measure F.Phase := F.smooth.phaseVolume

theorem measured : F.cotangent.PhaseVolume F.phaseVolume := F.smooth.phaseVolume_spec

theorem measure_unique {μ : Measure F.Phase} (hm : F.cotangent.PhaseVolume μ) :
    μ = F.phaseVolume := F.smooth.phaseVolume_unique hm

instance : F.phaseVolume.IsOpenPosMeasure := F.smooth.phaseVolume_openPos

instance : IsLocallyFiniteMeasure F.phaseVolume := F.measured.locallyFinite F.smooth

include F in
theorem finite : IsFiniteMeasure m := F.cotangent.finiteMeasure

end PositionAtlas

end BerryTabor.Canonical.Unity
