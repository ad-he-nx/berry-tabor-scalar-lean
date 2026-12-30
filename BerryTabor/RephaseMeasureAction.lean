module

public import BerryTabor.RephaseMeasure

@[expose] public section


/-! # The pushforward of phase volume to the normalized actions -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionBall
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Toroidal.FourierLocal
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} (F : ActionBall P)

local instance unitMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem volume_cell (d : ℕ) : volume (cell (0 : Rare.Box.Point d)) = 1 := by
  have he := (cell_preserving (0 : Rare.Box.Point d)).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ,Measure.restrict_apply_univ,measure_univ] using he

variable [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (h : P.Smooth b) (hv : P.PhaseVolume μ) [CompactSpace M]

include h hv in
theorem volume_subset {K : Set (Rare.Box.Point d)} (hk : MeasurableSet K) (hs : K ⊆ F.O) :
    μ (F.U ∩ F.A.action ⁻¹' K) = volume K := by
  have hm : MeasurableSet (F.U ∩ F.A.action ⁻¹' K) := (F.A.tube_open h F.opened).measurableSet.inter
    (hk.preimage (F.A.action_measurable h))
  have hr : F.U ∩ F.A.action ⁻¹' K ⊆ range F.A.phase :=
    inter_subset_left.trans (image_subset_range _ _)
  have he : coord d ⁻¹' K ⊆ ball F.center F.radius :=
    (preimage_mono hs).trans (by rw [F.preimage]; exact F.inside)
  rw [F.A.measure h hv hm hr,F.restrict_action hs,F.A.lifted_tube he,Measure.volume_eq_prod,
    Measure.prod_prod,volume_cell,one_mul]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hk.nullMeasurableSet

include h hv in
theorem volume_eq :
    (μ.restrict F.U).map F.A.action = volume.restrict F.O := by
  ext K hk
  rw [Measure.map_apply (F.A.action_measurable h) hk,
    Measure.restrict_apply (hk.preimage (F.A.action_measurable h)),Measure.restrict_apply hk,
    ← F.volume_subset h hv (hk.inter F.base.measurableSet) inter_subset_right]
  congr 1
  ext x
  exact ⟨fun hx => ⟨hx.2,hx.1,F.maps hx.2⟩,fun hx => ⟨hx.2.1,hx.1⟩⟩

end BerryTabor.Canonical.Unity.ActionBall
