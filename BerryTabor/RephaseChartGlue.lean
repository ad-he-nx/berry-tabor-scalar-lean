module

public import BerryTabor.RephaseChartAgreement

@[expose] public section


/-! # Finite gluing of local Lebesgue measures -/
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
theorem Smooth.glue (s : Finset I) :
    ∃ μ : Measure X, ∀ i, ∀ U ⊆ P.domain i, MeasurableSet U →
      (∀ x ∈ U, ∃ j ∈ s, x ∈ P.domain j) → μ U = volume (P.read i '' U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ U _ _ hu => ?_⟩
    have he : U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨j,hj,-⟩ := hu x hx
      exact Finset.notMem_empty j hj
    simp [he]
  | @insert k s hk ih =>
    obtain ⟨μ,hμ⟩ := ih
    refine ⟨P.chartMeasure k + μ.restrict (P.domain k)ᶜ,fun i U hi hm hu => ?_⟩
    let A := U ∩ P.domain k
    let B := U ∩ (P.domain k)ᶜ
    have hA : MeasurableSet A := hm.inter (h.domain_open k).measurableSet
    have hB : MeasurableSet B := hm.inter (h.domain_open k).measurableSet.compl
    have hs : A ⊆ P.domain i := inter_subset_left.trans hi
    have ht : B ⊆ P.domain i := inter_subset_left.trans hi
    have ha : P.chartMeasure k U = volume (P.read i '' A) :=
      (h.chartMeasure_apply k hm).trans (h.equal_volume inter_subset_right hs hA)
    have hb : (μ.restrict (P.domain k)ᶜ) U = volume (P.read i '' B) := by
      rw [Measure.restrict_apply hm]
      apply hμ i B ht hB
      intro x hx
      obtain ⟨j,hj,hj'⟩ := hu x hx.1
      have hn : j ≠ k := by rintro rfl; exact hx.2 hj'
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left hn,hj'⟩
    have he : U = A ∪ B := by unfold A B; grind
    have hd : Disjoint (P.read i '' A) (P.read i '' B) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hy'⟩
      exact hy.2 ((P.read_injOn i (ht hy) (hs hx) hy').symm ▸ hx.2)
    rw [Measure.add_apply,ha,hb,he,image_union,
      measure_union hd (h.read_measurable ht hB)]

variable [CompactSpace M]

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem finite_cover (P : CotangentAtlas m d X I) :
    ∃ s : Finset I, ∀ x : X, ∃ i ∈ s, x ∈ P.domain i := by
  obtain ⟨s,hu⟩ := isCompact_univ.elim_finite_subcover (fun i => (P.chart i).e.source)
    (fun i => (P.chart i).e.open_source) (fun u _ => mem_iUnion.mpr (P.cover u))
  refine ⟨s,fun x => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hu (mem_univ (P.project x)))
  obtain ⟨hi,hx⟩ := mem_iUnion.mp hi
  exact ⟨i,hi,hx⟩

include h in
theorem Smooth.phase_exists : ∃ μ : Measure X, P.PhaseVolume μ := by
  obtain ⟨s,hs⟩ := P.finite_cover
  obtain ⟨μ,hμ⟩ := h.glue s
  exact ⟨μ,fun i U hi hm => hμ i U hi hm (fun x _ => hs x)⟩

def Smooth.phaseVolume : Measure X := h.phase_exists.choose

theorem Smooth.phaseVolume_spec : P.PhaseVolume h.phaseVolume :=
  h.phase_exists.choose_spec

end CotangentAtlas
end BerryTabor.Canonical.Unity
