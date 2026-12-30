module

public import BerryTabor.ConcentrationReassemble
public import BerryTabor.Prevalence

@[expose] public section


/-!
# Countable intersections for a general action by smooth variations

Only completeness and a translation-invariant metric on the acting
additive group are needed. In particular its metric need not arise from
a vector-space norm. The background can be any Borel topological space.
-/

noncomputable section

namespace BerryTabor.Prevalent

open Probe Filter MeasureTheory Set Topology

variable {H E ι : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

private theorem on_support [MeasurableSpace E] (P : ProbabilityMeasure E)
    (K : Set E) (hk : MeasurableSet K) (hp : ∀ᵐ v ∂(P : Measure E), v ∈ K) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ MeasurePreserving Subtype.val μ
      (P : Measure E) := by
  let μ := Measure.comap (Subtype.val : K → E) (P : Measure E)
  have he : MeasurePreserving Subtype.val μ (P : Measure E) := by
    refine ⟨measurable_subtype_coe,?_⟩
    rw [show μ = _ from rfl, (MeasurableEmbedding.subtype_coe hk).map_comap,
      Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem hp]
  refine ⟨μ,⟨?_⟩,he⟩
  have hh := he.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ,measure_univ] using hh

section Normed

variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {shift : H → E → H}

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem split_sum {K : ℕ → Set E} (i : ℕ)
    (z : Remaining (fun j => ↥(K j)) i) (x : K i)
    (hs : Summable (fun j => (reassemble i z x j).val)) :
    (∑' j, (reassemble i z x j).val) =
      (∑' j, if hj : j = i then 0 else (z ⟨j,hj⟩).val) + x.val := by
  rw [hs.tsum_eq_add_tsum_ite i,add_comm,reassemble_same]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hj : j = i
  · simp [hj]
  · simp only [hj,dite_eq_right,ite_eq_right,not_false_eq_true,reassemble_other hj]

theorem nat_normed {P : ℕ → H → Prop} (hc : ∀ u, Continuous (shift u))
    (ha : ∀ u v w, shift u (v + w) = shift (shift u v) w)
    (hp : ∀ i, Prevalent shift (P i)) : Prevalent shift (fun u => ∀ i, P i u) := by
  classical
  choose A hA hgoal hp using hp
  refine ⟨⋂ i, A i, MeasurableSet.iInter hA,
    fun u hu i => hgoal i u (mem_iInter.mp hu i),?_⟩
  intro U hU
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let r (i : ℕ) := (ε/2) * (1/2:ℝ)^i
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have hsum : HasSum r ε := by
    simpa only [div_mul_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
      hasSum_geometric_two.mul_left (ε/2)
  choose ν K hK hk hv ht using fun i => hp i (Metric.closedBall 0 (r i))
    (Metric.closedBall_mem_nhds _ (hr i))
  have hcomp : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp (hK i)
  choose μ hμ hm using fun i => on_support (ν i) (K i) (hK i).measurableSet (hv i)
  let Ω := ∀ i, K i
  let f (z : Ω) : E := ∑' i, (z i).val
  have hb (i : ℕ) (z : Ω) : ‖(z i).val‖ ≤ r i := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hk i (z i).property
  have hs (z : Ω) : Summable (fun i => (z i).val) :=
    .of_norm_bounded hsum.summable (fun i => hb i z)
  have hf : Continuous f := continuous_tsum (fun i =>
    continuous_subtype_val.comp (continuous_apply i)) hsum.summable hb
  let Q : ProbabilityMeasure Ω := ⟨Measure.infinitePi μ,inferInstance⟩
  have hcf := isCompact_range hf
  refine ⟨Q.map f,range f,hcf,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    apply he
    rw [Metric.mem_closedBall,dist_zero_right]
    have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hb i z) hsum.summable
    exact (norm_tsum_le_tsum_norm hn).trans
      ((hn.tsum_le_tsum (fun i => hb i z) hsum.summable).trans_eq hsum.tsum_eq)
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hcf.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro u
  simp only [mem_iInter,ae_all_iff]
  intro i
  have ha' : MeasurableSet {v | shift u v ∈ A i} := (hc u).measurable (hA i)
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable ha']
  refine ae_reassemble μ i (hf.measurable ha') fun z => ?_
  let v : E := ∑' j, if hj : j = i then 0 else (z ⟨j,hj⟩).val
  filter_upwards [(hm i).quasiMeasurePreserving.ae (ht i (shift u v))] with x hx
  have hh : f (reassemble i z x) = v + x.val := split_sum i z x (hs _)
  rw [hh,ha]
  exact hx

end Normed

variable [MetricSpace E] [AddCommGroup E] [CompleteSpace E] [IsIsometricVAdd E E]
    [MeasurableSpace E] [BorelSpace E] {shift : H → E → H}

theorem all [Countable ι] {P : ι → H → Prop}
    (hc : ∀ u, Continuous (shift u)) (ha : ∀ u v w, shift u (v + w) = shift (shift u v) w)
    (hp : ∀ i, Prevalent shift (P i)) : Prevalent shift (fun u => ∀ i, P i u) := by
  let : Norm E := ⟨dist 0⟩
  let : NormedAddCommGroup E := NormedAddCommGroup.ofAddDist (fun _ => rfl)
    (fun x y z => (dist_add_left z x y).symm.le)
  cases isEmpty_or_nonempty ι with
  | inl he =>
    refine ⟨univ,MeasurableSet.univ,fun H _ i => isEmptyElim i,?_⟩
    intro U hU
    refine ⟨⟨Measure.dirac 0,inferInstance⟩,{0},isCompact_singleton,
      singleton_subset_iff.mpr (mem_of_mem_nhds hU),?_,fun H => .of_forall fun _ => mem_univ _⟩
    exact (ae_dirac_iff (measurableSet_singleton _)).mpr (mem_singleton _)
  | inr hi =>
    obtain ⟨f,hf⟩ := exists_surjective_nat ι
    simp_rw [hf.forall]
    exact nat_normed hc ha fun i => hp (f i)

theorem and {P Q : H → Prop}
    (hc : ∀ u, Continuous (shift u)) (ha : ∀ u v w, shift u (v + w) = shift (shift u v) w)
    (hp : Prevalent shift P) (hq : Prevalent shift Q) :
    Prevalent shift (fun u => P u ∧ Q u) := by
  let R (i : Bool) := if i then P else Q
  have hr : ∀ i, Prevalent shift (R i) := by
    rintro (_|_)
    · exact hq
    · exact hp
  obtain ⟨A,hA,h,hh⟩ := all hc ha hr
  exact ⟨A,hA,fun u hu => ⟨h u hu true,h u hu false⟩,hh⟩

end BerryTabor.Prevalent

