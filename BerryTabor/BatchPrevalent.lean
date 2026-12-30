module

public import BerryTabor.BatchCongruent
public import BerryTabor.Localization

@[expose] public section


/-! # A common compact probe in the physical action space for a prescribed family -/
noncomputable section
namespace BerryTabor.Batch
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)

variable {m d n : ℕ}

def perturb (N : ℕ) (ξ : Ω m d) (k : Fin m) : FunctionSpace d :=
  (Cube.atlas d).probe N (draw ξ k)

lemma perturb_continuous (m d N : ℕ) : Continuous (perturb (m := m) (d := d) N) :=
  continuous_pi fun k => ((Cube.atlas d).probe_continuous N).comp
    (continuous_pi fun i => continuous_apply (k,i))

theorem perturb_small {U : Set (Fin m → FunctionSpace d)} (hU : U ∈ 𝓝 0) :
    ∃ N, range (perturb (m := m) (d := d) N) ⊆ U := by
  by_contra! h
  have hn : ∀ N, ∃ ξ : Ω m d, perturb N ξ ∉ U := by
    intro N
    obtain ⟨_,⟨ξ,rfl⟩,hx⟩ := Set.not_subset.mp (h N)
    exact ⟨ξ,hx⟩
  choose ξ hξ using hn
  have ht : Tendsto (fun N => perturb N (ξ N)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k => (Cube.atlas d).probe_tendsto (fun N => draw (ξ N) k)
  obtain ⟨N,hmem⟩ := (ht.eventually hU).exists
  exact hξ N hmem

def property (F : Fin m → Frame d) (L : ℝ) (H : FunctionSpace d) :=
  Simultaneous (fun k => H.val ∘ (F k).chart L)


variable (F : Fin m → Frame (n+2)) {L : ℝ}

theorem measurable_property (L : ℝ) : MeasurableSet {H | property F L H} := by
  apply measurable_event (F := fun H : FunctionSpace (n+2) =>
    fun k => H.val ∘ (F k).chart L)
  · intro k
    have hc : Continuous (fun z : FunctionSpace (n+2) × Point (n+2) =>
        (z.1,(F k).chart L z.2)) :=
      continuous_fst.prodMk (((F k).chart_smooth L).continuous.comp continuous_snd)
    exact ((Cube.variation_joint _).continuous.comp hc).measurable
  · exact fun H k => H.smooth.comp ((F k).chart_smooth L)
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      ((F k).pull_continuous L).measurable (Cube.increasing_open _).measurableSet

theorem extended_ae (hL : 0 < L) (c : Fin m → FunctionSpace (n+2))
    (hc : ∀ i j x, x ∈ core (F j).lo L → (c i).val x = if i = j then 1 else 0)
    (N : ℕ) (H : FunctionSpace (n+2)) :
    ∀ᵐ ξ ∂law m (n+2), property F L (Cube.translate H (extend F L c (perturb N ξ))) := by
  let T := fun i => H.val ∘ (F i).chart L
  have hs (i) : ContDiff ℝ ∞ (T i) := H.smooth.comp ((F i).chart_smooth L)
  filter_upwards [rational_ae T N hs] with ξ hξ
  let v := perturb N ξ
  let G := Cube.translate H (extend F L c v)
  apply hξ.congr (fun i => Cube.smooth _ _ (hs i) _)
    (fun i => G.smooth.comp ((F i).chart_smooth L))
  intro i x hx
  change H.val ((F i).chart L x) + (v i).val x =
    H.val ((F i).chart L x) + (extend F L c v).val ((F i).chart L x)
  rw [extend_identity F hL hc v i hx]


theorem prevalent (hL : 0 < L)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L)) :
    Prevalent Cube.translate (property F L) := by
  refine ⟨_,measurable_property F L, fun _ h => h, ?_⟩
  intro U hU
  obtain ⟨c,hc⟩ := separate F hd
  have he := extend_continuous F L c
  have hu : extend F L c ⁻¹' U ∈ 𝓝 0 := he.continuousAt.preimage_mem_nhds
    (by rw [extend_zero]; exact hU)
  obtain ⟨N,hN⟩ := perturb_small hu
  let f := extend F L c ∘ (perturb (m := m) (d := n+2) N)
  have hf : Continuous f := he.comp (perturb_continuous _ _ _)
  have hk := isCompact_range hf
  let P : ProbabilityMeasure (Ω m (n+2)) := ⟨law _ _,inferInstance⟩
  refine ⟨P.map f,range f,hk,?_,?_,?_⟩
  · rintro _ ⟨ξ,rfl⟩
    exact hN (mem_range_self ξ)
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hf.measurable.aemeasurable
      (show MeasurableSet {v | v ∈ range f} from hk.measurableSet)]
    exact .of_forall fun _ => mem_range_self _
  intro H
  change ∀ᵐ v ∂(P.map f : Measure (FunctionSpace (n+2))), property F L (Cube.translate H v)
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hf.measurable.aemeasurable
    (show MeasurableSet {v | property F L (Cube.translate H v)}
      from (Cube.translate_continuous H).measurable (measurable_property F L))]
  exact extended_ae F hL c hc N H

end BerryTabor.Batch

