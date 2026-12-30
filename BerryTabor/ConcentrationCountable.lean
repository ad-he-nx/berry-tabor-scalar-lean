module

public import BerryTabor.ConcentrationReassemble
public import BerryTabor.ConcentrationWindowSeries

@[expose] public section


/-!
# Countable intersections of prevalent sets of smooth principal symbols

Choose an independent compact probe at each index, with support shrinking
in successively higher derivative orders. Their sum has compact image in
the prescribed neighborhood. Conditional on all other probes, varying a
single coordinate translates the remaining sum by that coordinate alone.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point)

variable {d n : ℕ}

private theorem on_support (P : ProbabilityMeasure (Variation (Point d)))
    (K : Set (Variation (Point d))) (hk : IsCompact K)
    (hp : ∀ᵐ H ∂(P : Measure (Variation (Point d))), H ∈ K) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ MeasurePreserving Subtype.val μ
      (P : Measure (Variation (Point d))) := by
  let μ := Measure.comap (Subtype.val : K → Variation (Point d))
    (P : Measure (Variation (Point d)))
  have he : MeasurePreserving Subtype.val μ (P : Measure (Variation (Point d))) := by
    refine ⟨measurable_subtype_coe,?_⟩
    rw [show μ = _ from rfl, (MeasurableEmbedding.subtype_coe hk.measurableSet).map_comap,
      Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem hp]
  refine ⟨μ,⟨?_⟩,he⟩
  have hh := he.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ,measure_univ] using hh

private theorem split_sum {K : ℕ → Set (Variation (Point d))}
    [∀ i, CompactSpace (K i)] (S : WindowSeries d n (∀ i, K i))
    (hs : ∀ i z, S.term i z = (z i).val) (i : ℕ)
    (z : Remaining (fun j => ↥(K j)) i) (v : K i)
    (H : Variation (Point d)) :
    ∃ B : Variation (Point d), ∀ u : K i,
      translate H (S.total (reassemble i z u)) = translate B u.val := by
  let W := (S.total (reassemble i z v))
  let B : Variation (Point d) := ⟨H.val + (W.val - v.val.val),
    H.smooth.add (W.smooth.sub v.val.smooth)⟩
  refine ⟨B,fun u => variation_eq ?_⟩
  funext x
  let f (u : K i) (j : ℕ) := (S.term j (reassemble i z u)).val x
  have he (u : K i) : (∑' j, f u j) = u.val.val x +
      ∑' j, if j = i then 0 else f v j := by
    rw [(show Summable (f u) from S.summable (reassemble i z u) x).tsum_eq_add_tsum_ite i]
    congr 1
    · simp [f,hs]
    · refine tsum_congr fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      · simp only [f,hs,reassemble_other hj]
  change H.val x + (∑' j, f u j) =
    H.val x + ((∑' j, f v j) - v.val.val x) + u.val.val x
  rw [he u, he v]
  ring

/-- Variations identically zero outside a fixed action domain. -/
def supported (W : Set (Point d)) : Set (Variation (Point d)) :=
  {v | ∀ x ∉ W, v.val x = 0}

/-- Borel events with transverse measures supported inside the action domain.
The probability is first expressed on the ambient space for taking sums. -/
structure Transverse (W : Set (Point d)) (P : Variation (Point d) → Prop) : Prop where
  measurable : MeasurableSet {H | P H}
  probe : ∀ U ∈ 𝓝 (0 : Variation (Point d)), ∃ (Q : ProbabilityMeasure (Variation (Point d)))
    (K : Set (Variation (Point d))), IsCompact K ∧ K ⊆ U ∩ supported W ∧
      (∀ᵐ H ∂(Q : Measure (Variation (Point d))), H ∈ K) ∧
      ∀ H, ∀ᵐ v ∂(Q : Measure (Variation (Point d))), P (translate H v)

theorem Transverse.nat {W : Set (Point d)} {P : ℕ → Variation (Point d) → Prop}
    (hp : ∀ i, Transverse W (P i)) : Transverse W (fun H => ∀ i, P i H) := by
  classical
  refine ⟨?_,?_⟩
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (hp i).measurable
  intro U hU
  obtain ⟨n,hn⟩ := window_subset hU
  choose ν K hK hk hv ht using fun i => (hp i).probe (window d (n+i+1)) (window_mem _ _)
  have hc : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp (hK i)
  have hs : ∀ i, SecondCountableTopology (K i) := fun i => compact_secondCountable (hK i)
  choose μ hμ hm using fun i => on_support (ν i) (K i) (hK i) (hv i)
  let Ω := ∀ i, K i
  let S : WindowSeries d n Ω :=
    ⟨fun i z => (z i).val,fun i => continuous_subtype_val.comp (continuous_apply i),
      fun i z => (hk i (z i).property).1⟩
  let Q : ProbabilityMeasure Ω := ⟨Measure.infinitePi μ,inferInstance⟩
  have hf := S.continuous_total
  have hr := isCompact_range hf
  refine ⟨Q.map S.total,range S.total,hr,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    refine ⟨hn (S.total_mem z),fun x hx => ?_⟩
    change (∑' i, (z i).val.val x) = 0
    simp_rw [show ∀ i, (z i).val.val x = 0 from fun i => (hk i (z i).property).2 x hx]
    exact tsum_zero
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range S.total} from hr.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro H
  simp only [ae_all_iff]
  intro i
  have ha' : MeasurableSet {v | P i (translate H v)} :=
    (translate_continuous H).measurable (hp i).measurable
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable ha']
  refine ae_reassemble μ i (hf.measurable ha') fun z => ?_
  obtain ⟨v,hv⟩ := (hv i).exists
  obtain ⟨B,hB⟩ := split_sum (K := K) S (fun _ _ => rfl) i z ⟨v,hv⟩ H
  filter_upwards [(hm i).quasiMeasurePreserving.ae (ht i B)] with u hu
  rw [hB u]
  exact hu

theorem Transverse.all {W : Set (Point d)} {ι : Type*} [Countable ι]
    {P : ι → Variation (Point d) → Prop} (hp : ∀ i, Transverse W (P i)) :
    Transverse W (fun H => ∀ i, P i H) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    refine ⟨?_,fun U hU => ?_⟩
    · simp
    · refine ⟨⟨Measure.dirac 0,inferInstance⟩,{0},isCompact_singleton,
        singleton_subset_iff.mpr ⟨mem_of_mem_nhds hU,fun _ _ => rfl⟩,?_,
        fun H => .of_forall fun _ i => isEmptyElim i⟩
      exact (ae_dirac_iff (measurableSet_singleton _)).mpr (mem_singleton _)
  | inr hi =>
    obtain ⟨f,hf⟩ := exists_surjective_nat ι
    simp_rw [hf.forall]
    exact Transverse.nat fun i => hp (f i)

theorem Transverse.and {W : Set (Point d)} {P Q : Variation (Point d) → Prop}
    (hp : Transverse W P) (hq : Transverse W Q) :
    Transverse W (fun H => P H ∧ Q H) := by
  let R (i : Bool) := if i then P else Q
  have hr : ∀ i, Transverse W (R i) := by
    rintro (_|_)
    · exact hq
    · exact hp
  simpa only [Bool.forall_bool, R, Bool.false_eq_true, not_false_eq_true,
    ite_eq_right, ite_eq_left, and_comm] using Transverse.all hr

instance (W : Set (Point d)) : Zero ↥(supported W) :=
  ⟨⟨0,fun _ _ => rfl⟩⟩

def shiftOn (W : Set (Point d)) (H : Variation (Point d)) (v : supported W) :=
  translate H v.val

theorem Transverse.prevalent {W : Set (Point d)} {P : Variation (Point d) → Prop}
    (hp : Transverse W P) : Prevalent (shiftOn W) P := by
  refine ⟨_,hp.measurable,fun _ h => h,fun U hU => ?_⟩
  have hw : U ∈ comap (Subtype.val : supported W → Variation (Point d)) (𝓝 0) := by
    change U ∈ comap Subtype.val (𝓝 ((0 : supported W).val))
    rw [← nhds_subtype_eq_comap (h := (0 : supported W).property)]
    exact hU
  obtain ⟨V,hV,hv⟩ := mem_comap.mp hw
  obtain ⟨Q,K,hK,hk,ha,ht⟩ := hp.probe V hV
  obtain ⟨μ,hμ,hm⟩ := on_support Q K hK ha
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (z : K) : supported W := ⟨z.val,(hk z.property).2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let ν : ProbabilityMeasure K := ⟨μ,hμ⟩
  have hr := isCompact_range hf
  refine ⟨ν.map f,range f,hr,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact hv (show f z ∈ Subtype.val ⁻¹' V from (hk z.property).1)
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hr.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro H
  have hc : Continuous (shiftOn W H) := (translate_continuous H).comp continuous_subtype_val
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | shiftOn W H v ∈ {H | P H}} from hc.measurable hp.measurable)]
  exact hm.quasiMeasurePreserving.ae (ht H)

theorem prevalent_nat {P : ℕ → Variation (Point d) → Prop}
    (hp : ∀ i, Prevalent translate (P i)) :
    Prevalent translate (fun H => ∀ i, P i H) := by
  choose A hA ha hp using hp
  have he (i : ℕ) : Transverse univ (fun H => H ∈ A i) := by
    refine ⟨hA i,fun U hU => ?_⟩
    obtain ⟨Q,K,hK,hk,hv,ht⟩ := hp i U hU
    exact ⟨Q,K,hK,fun v hv => ⟨hk hv,fun x hx => (hx (mem_univ x)).elim⟩,hv,ht⟩
  have hh := Transverse.nat he
  refine ⟨_, hh.measurable, fun H hH i => ha i H (hH i), fun U hU => ?_⟩
  obtain ⟨Q,K,hK,hk,hv,ht⟩ := hh.probe U hU
  exact ⟨Q,K,hK,fun v hv => (hk hv).1,hv,ht⟩

theorem prevalent_all {ι : Type*} [Countable ι] {P : ι → Variation (Point d) → Prop}
    (hp : ∀ i, Prevalent translate (P i)) :
    Prevalent translate (fun H => ∀ i, P i H) := by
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
    exact prevalent_nat fun i => hp (f i)

end BerryTabor.Cube

