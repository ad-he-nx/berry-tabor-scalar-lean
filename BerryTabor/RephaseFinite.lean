module

public import BerryTabor.RephaseOriginal

@[expose] public section


/-! # Local finiteness of phase volume in cotangent coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Unity.CotangentAtlas
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I}
    [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem PhaseVolume.locallyFinite (hv : P.PhaseVolume μ) (h : P.Smooth b) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  obtain ⟨i,hi⟩ := P.cover (P.project x)
  let c := P.read i x
  let U := P.domain i ∩ (P.read i) ⁻¹' ball c 1
  have ho : IsOpen U := (h.forward i).continuousOn.isOpen_inter_preimage
    (h.domain_open i) isOpen_ball
  refine ⟨U,ho.mem_nhds ⟨hi,mem_ball_self one_pos⟩,?_⟩
  rw [hv i U inter_subset_left ho.measurableSet]
  have hs : P.read i '' U ⊆ closedBall c 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact ball_subset_closedBall hy.2
  exact lt_of_le_of_lt (measure_mono hs) (isCompact_closedBall _ _).measure_lt_top

end BerryTabor.Canonical.Unity.CotangentAtlas
