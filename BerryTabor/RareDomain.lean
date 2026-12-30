module

public import BerryTabor.RareCubeSlice

@[expose] public section


/-!
# Restricting the full random level map to retained cells

On each retained region the proposed level must agree with the corresponding
cube rule for every coefficient vector. No condition on the level map is
needed off these regions to identify the removed part's mass.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Box

variable {Q Z U : Type} [Fintype Q] [MeasurableSpace Z] [MeasurableSpace U]

lemma prod_restrict_union (μ : Measure Z) [SFinite μ] (P : Measure U) [SFinite P]
    {s : Q → Set Z} (hd : Pairwise (Function.onFun Disjoint s))
    (hm : ∀ q, MeasurableSet (s q)) :
    (μ.restrict (⋃ q, s q)).prod P = ∑ q, (μ.restrict (s q)).prod P := by
  have he (v : Set Z) : (μ.restrict v).prod P = (μ.prod P).restrict (v ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hx : (⋃ q, s q) ×ˢ (univ : Set U) = ⋃ q, s q ×ˢ univ := by ext; simp
  have hd' : Pairwise (Function.onFun Disjoint (fun q => s q ×ˢ (univ : Set U))) := by
    intro q r hqr
    exact disjoint_left.mpr fun _ hp hr => disjoint_left.mp (hd hqr) hp.1 hr.1
  simp_rw [he]
  rw [hx,Measure.restrict_iUnion hd' (fun q => (hm q).prod MeasurableSet.univ),
    Measure.sum_fintype]

/-- Integrating the random coefficients preserves the volume of a set. -/
lemma image_volume (μ : Measure Z) (P : Measure U) [IsProbabilityMeasure P]
    (s : Set Z) {f : Z × U → ℝ} (hf : Measurable f) :
    (((μ.restrict s).prod P).map f).real univ = μ.real s := by
  rw [Measure.real_def,Measure.map_apply hf MeasurableSet.univ, preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ,mul_one]
  rfl

namespace Tiling

variable {n : ℕ} {c : Constants} {h : ℝ} (T : Tiling n c h)

abbrev Draws := T.Q → Probe.CoeffVector (n+2)

def law : Measure T.Draws := Measure.pi (fun _ => Probe.vectorLaw _)

instance law_prob : IsProbabilityMeasure T.law := by unfold law; infer_instance

lemma preserving (q : T.Q) :
    MeasurePreserving (fun v : T.Draws => v q) T.law (Probe.vectorLaw (n+2)) := by
  classical
  refine ⟨measurable_pi_apply _, ?_⟩
  unfold law
  rw [Measure.pi_map_eval]
  simp

def region (q : T.Q) := (T.P.data q).region

def union := ⋃ q, T.region q

/-- Agreement of the full domain rule with the one-cube formula on the
retained cores. -/
def Local (f : Point (n+2) → T.Draws → ℝ) : Prop :=
  ∀ q, ∀ x ∈ T.region q, ∀ v, f x v = (T.B q).level h x (v q)

variable {T} {f : Point (n+2) → T.Draws → ℝ}

theorem Local.image (hf : T.Local f) (q : T.Q) :
    (((volume.restrict (T.region q)).prod T.law).map (Function.uncurry f)) = T.field.image q := by
  have hp := (MeasurePreserving.id (volume.restrict (T.region q))).prod (T.preserving q)
  change _ = (((volume.restrict (T.region q)).prod (Probe.vectorLaw (n+2))).map
    (Function.uncurry ((T.B q).level h)))
  rw [← hp.map_eq, Measure.map_map ((T.B q).level_measurable h) hp.measurable]
  refine Measure.map_congr ?_
  have he : ∀ᵐ p ∂(volume.restrict (T.region q)).prod T.law, p.1 ∈ T.region q :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (T.P.data q).region_measurable)
  filter_upwards [he] with p hx
  exact hf q p.1 hx p.2

theorem Local.kept (hf : T.Local f) (hm : Measurable (Function.uncurry f))
    (hd : Pairwise (Function.onFun Disjoint T.region)) :
    ((volume.restrict T.union).prod T.law).map (Function.uncurry f) = T.field.kept := by
  unfold union Model.SiteField.kept
  rw [prod_restrict_union volume T.law hd (fun q => (T.P.data q).region_measurable),
    Measure.map_finset_sum hm.aemeasurable]
  exact Finset.sum_congr rfl fun q _ => hf.image q

theorem Local.domain (hf : T.Local f) (hm : Measurable (Function.uncurry f))
    (hd : Pairwise (Function.onFun Disjoint T.region))
    {S : Set (Point (n+2))} (hS : MeasurableSet S) (hu : T.union ⊆ S) :
    ((volume.restrict S).prod T.law).map (Function.uncurry f) =
      T.field.kept + ((volume.restrict (S \ T.union)).prod T.law).map (Function.uncurry f) := by
  have hm' : MeasurableSet T.union :=
    MeasurableSet.iUnion fun q => (T.P.data q).region_measurable
  have he : volume.restrict S = volume.restrict T.union + volume.restrict (S \ T.union) := by
    rw [← Measure.restrict_union disjoint_sdiff_right (hS.diff hm'), union_sdiff_self,
      union_eq_self_of_subset_left hu]
  rw [he,Measure.add_prod, Measure.map_add _ _ hm,hf.kept hm hd]

end Tiling
end BerryTabor.Rare.Box
