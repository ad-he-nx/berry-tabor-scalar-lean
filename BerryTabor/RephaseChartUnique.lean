module

public import BerryTabor.RephaseChartGlue

@[expose] public section


/-! # Uniqueness and positivity of phase volume -/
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

variable [TopologicalSpace X] [ChartedSpace (Space b) X] (h : P.Smooth b)
variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} {S : Set X}

include h in
theorem PhaseVolume.unique [CompactSpace M] (hμ : P.PhaseVolume μ) (hν : P.PhaseVolume ν) :
    μ = ν := by
  obtain ⟨s,hs⟩ := P.finite_cover
  have he : ⋃ i ∈ (s : Set I), P.domain i = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,hi,hx⟩ := hs x
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩
  apply (Measure.ext_iff_of_biUnion_eq_univ s.countable_toSet he).mpr
  intro i _
  ext1 S hS
  have hm := hS.inter (h.domain_open i).measurableSet
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS,
    hμ i _ inter_subset_right hm,hν i _ inter_subset_right hm]

include h in
theorem PhaseVolume.positive (hμ : P.PhaseVolume μ) {U : Set X} (ho : IsOpen U)
    (hu : U.Nonempty) : 0 < μ U := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨i,hi⟩ := P.cover (P.project x)
  let V := U ∩ P.domain i
  have hv : IsOpen V := ho.inter (h.domain_open i)
  apply lt_of_lt_of_le _ (measure_mono (show V ⊆ U from inter_subset_left))
  rw [hμ i _ inter_subset_right hv.measurableSet]
  have hw : IsOpen (P.read i '' V) :=
    ((h.chart i).isOpen_image_iff_of_subset_source (show V ⊆ _ from inter_subset_right)).mpr hv
  exact hw.measure_pos volume ⟨_,mem_image_of_mem _ (show x ∈ V from ⟨hx,hi⟩)⟩

theorem Smooth.phaseVolume_unique [CompactSpace M] (hμ : P.PhaseVolume μ) :
    μ = h.phaseVolume := PhaseVolume.unique h hμ h.phaseVolume_spec

theorem Smooth.phaseVolume_openPos [CompactSpace M] :
    h.phaseVolume.IsOpenPosMeasure :=
  ⟨fun _ ho hu => (PhaseVolume.positive h h.phaseVolume_spec ho hu).ne'⟩

end CotangentAtlas
end BerryTabor.Canonical.Unity
