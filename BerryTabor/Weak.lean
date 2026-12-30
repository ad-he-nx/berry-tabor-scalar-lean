module

public import BerryTabor.Moments
public import Mathlib.MeasureTheory.Measure.Regular

public import Mathlib.Topology.UrysohnsLemma

@[expose] public section


/-!
# Weak convergence from the Laplace functional

The compact subsets used for inner approximation are taken on the
probability space generating the limit. No second countability of the
uncountable product of test coordinates is needed.
-/
noncomputable section
namespace BerryTabor.Counting
open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem Converges.weak {ι : Type*} {L : Filter ι} [L.NeBot] [L.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure Counting}
    {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (P : ProbabilityMeasure Ω) [(P : Measure Ω).InnerRegular]
    {X : Ω → Counting} (hX : Continuous X)
    (H : Converges μ L (P.map X)) :
    Tendsto μ L (𝓝 (P.map X)) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  rw [P.map_apply' hX.measurable.aemeasurable hG.measurableSet,
    (hG.preimage hX).measurableSet.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  obtain ⟨U,hU,rfl⟩ := inducing.isOpen_iff.mp hG
  have he := inducing.continuous.comp hX
  have hd : Disjoint Uᶜ ((embed ∘ X) '' K) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y,hy,rfl⟩ := hy
    exact hx (hK hy)
  obtain ⟨f,hzero,hone,hunit⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl (hc.image he).isClosed hd
  have hlo : (P : Measure Ω).real K ≤ W (P.map X) f := by
    rw [W, ProbabilityMeasure.toMeasure_map, integral_map (f := fun m : Counting => f m.embed) hX.measurable.aemeasurable
      (f.continuous.comp inducing.continuous).aestronglyMeasurable,
      ← integral_indicator_one hc.measurableSet]
    have hi : Integrable (fun x => f (embed (X x))) (P : Measure Ω) :=
      (integrable_const ‖f‖).mono' (f.continuous.comp he).aestronglyMeasurable
        (.of_forall fun _ => f.norm_coe_le_norm _)
    apply integral_mono ((integrable_const (1:ℝ)).indicator hc.measurableSet) hi
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hone (mem_image_of_mem _ hx)).ge
    rw [indicator_of_notMem hx]
    exact (hunit _).1
  have hhi (i : ι) : W (μ i) f ≤ (μ i : Measure Counting).real (embed ⁻¹' U) := by
    rw [← integral_indicator_one hG.measurableSet]
    apply integral_mono (wi _ _) ((integrable_const (1:ℝ)).indicator hG.measurableSet)
    intro x
    by_cases hx : x ∈ embed ⁻¹' U
    · rw [indicator_of_mem hx]
      exact (hunit _).2
    rw [indicator_of_notMem hx]
    exact (hzero (show embed x ∈ Uᶜ from hx)).le
  apply le_trans (b := ENNReal.ofReal (W (P.map X) f))
  · exact (ofReal_measureReal (μ := (P : Measure Ω)) (s := K)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hlo)
  rw [← (ENNReal.tendsto_ofReal (H.cube f)).liminf_eq]
  refine liminf_le_liminf (.of_forall fun i => ?_)
  exact (ENNReal.ofReal_le_ofReal (hhi i)).trans_eq (ofReal_measureReal (measure_ne_top _ _))

end BerryTabor.Counting
