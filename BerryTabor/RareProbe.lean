module

public import BerryTabor.RareSite
public import BerryTabor.ConcentrationLaw
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-!
# The scalar law and independent coordinates of the compact probe

An independent redraw of any coefficient preserves the whole vector law.
The old coordinate may remain in the background because the level formula
after the redraw does not use it.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Probe

def upper := 1 / (∫ y : ℝ, coefficientBump y)

lemma upper_nonneg : 0 ≤ upper :=
  div_nonneg zero_le_one coefficientBump.integral_pos.le

lemma derivative_bound : ∃ K : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, ‖deriv density x‖ ≤ K :=
  isCompact_Icc.exists_bound_of_continuousOn
    (density_smooth.continuous_deriv (by simp)).continuousOn

def lipschitz := derivative_bound.choose

lemma lipschitz_nonneg : 0 ≤ lipschitz :=
  (norm_nonneg _).trans (derivative_bound.choose_spec 0 (by norm_num))

def weight : Rare.Weight (-1) 1 upper lipschitz where
  w := density
  ends := by
    have hz (x : ℝ) (hx : x ∉ Ioo (-1 : ℝ) 1) : density x = 0 := by
      by_contra h
      exact hx (density_support ▸ show x ∈ Function.support density from h)
    exact ⟨hz _ (by simp),hz _ (by simp)⟩
  nonneg x _ := density_nonneg x
  bounded x _ := density_bound x
  lip x hx y hy := by
    have ht := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => density_smooth.differentiable (by simp) z)
      derivative_bound.choose_spec hy hx
    simpa [Real.norm_eq_abs, lipschitz] using ht
  C_nonneg := upper_nonneg
  W_nonneg := lipschitz_nonneg

theorem weight_law : weight.law = realLaw := by
  unfold Rare.Weight.law
  rw [← restrict_withDensity measurableSet_Icc]
  exact Measure.restrict_eq_self_of_ae_mem realLaw_in_interval

instance : IsProbabilityMeasure weight.law := by rw [weight_law]; infer_instance

theorem scalar_law : Rare.CoefficientLaw realLaw (2 * upper) :=
  weight_law ▸ weight.coefficient

/-- A measurable retraction from real coefficients onto the compact support. -/
def clip (x : ℝ) : Coeff := ⟨max (-1) (min x 1), le_max_left _ _,
  max_le (by norm_num) (min_le_right _ _)⟩

lemma clip_val {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (clip x : ℝ) = x := by
  simp [clip, min_eq_left hx.2, max_eq_right hx.1]

lemma clip_measurable : Measurable clip :=
  (measurable_const.max (measurable_id.min measurable_const)).subtype_mk

theorem clip_law : MeasurePreserving clip realLaw coeffLaw := by
  refine ⟨clip_measurable, ?_⟩
  rw [← coeffLaw_map, Measure.map_map clip_measurable measurable_subtype_coe]
  have h : (clip ∘ (Subtype.val : Coeff → ℝ)) = id :=
    funext fun x => Subtype.ext (clip_val x.property)
  rw [h,Measure.map_id]

variable {d : ℕ}

def redraw (i : Axis d) (p : CoeffVector d × Coeff) := Function.update p.1 i p.2

lemma redraw_measurable (i : Axis d) : Measurable (redraw i) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    simpa [redraw] using (measurable_snd : Measurable (Prod.snd : CoeffVector d × Coeff → Coeff))
  · simpa [redraw,hj,Function.comp_def] using
      ((measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : CoeffVector d × Coeff → CoeffVector d)))

theorem redraw_law (i : Axis d) :
    MeasurePreserving (redraw i) ((vectorLaw d).prod coeffLaw) (vectorLaw d) := by
  refine ⟨redraw_measurable i, (Measure.pi_eq (μ := fun _ : Axis d => coeffLaw)
    (fun s hs => ?_)).symm⟩
  let t (j : Axis d) := if j = i then (univ : Set Coeff) else s j
  have he : redraw i ⁻¹' univ.pi s = univ.pi t ×ˢ s i := by
    ext p
    constructor
    · intro hp
      refine ⟨fun j hj => ?_, ?_⟩
      · by_cases h : j = i
        · simp [t,h]
        · simpa [t,h,redraw] using hp j (show j ∈ (univ : Set (Axis d)) by simp)
      · simpa [redraw] using hp i (show i ∈ (univ : Set (Axis d)) by simp)
    · intro hp j hj
      by_cases h : j = i
      · subst j
        simpa [redraw] using hp.2
      · simpa [t,h,redraw] using hp.1 j hj
  rw [Measure.map_apply (redraw_measurable i) (MeasurableSet.pi Set.countable_univ
    (fun j _ => hs j)), he,Measure.prod_prod, vectorLaw, Measure.pi_pi,
    ← Finset.prod_erase_mul Finset.univ (fun j => coeffLaw (t j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => coeffLaw (s j)) (Finset.mem_univ i)]
  have heq : coeffLaw (t i) = 1 := by simp [t]
  rw [heq,mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [t,(Finset.mem_erase.mp hj).1]

def insertReal (i : Axis d) (p : CoeffVector d × ℝ) := redraw i (p.1,clip p.2)

theorem insertReal_law (i : Axis d) :
    MeasurePreserving (insertReal i) ((vectorLaw d).prod realLaw) (vectorLaw d) :=
  (redraw_law i).comp ((MeasurePreserving.id _).prod clip_law)

def constantAxis (d : ℕ) : Axis d := Sum.inl none

def linearAxis (k : Fin d) : Axis d := Sum.inl (some k)

def insertConstant (p : CoeffVector d × ℝ) : CoeffVector d := insertReal (constantAxis d) p

def insertPair (k : Fin d) (p : CoeffVector d × ℝ × ℝ) : CoeffVector d :=
  insertConstant (insertReal (linearAxis k) (p.1,p.2.1), p.2.2)

theorem insertConstant_law (d : ℕ) :
    MeasurePreserving insertConstant ((vectorLaw d).prod weight.law) (vectorLaw d) := by
  rw [weight_law]
  exact insertReal_law (constantAxis d)

theorem insertPair_law (k : Fin d) :
    MeasurePreserving (insertPair k) ((vectorLaw d).prod (realLaw.prod realLaw)) (vectorLaw d) :=
  (insertReal_law (constantAxis d)).comp
    (((insertReal_law (linearAxis k)).prod (MeasurePreserving.id realLaw)).comp
      (measurePreserving_prodAssoc (vectorLaw d) realLaw realLaw).symm)

lemma insertConstant_value (v : CoeffVector d) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (insertConstant (v,x) (constantAxis d) : ℝ) = x := by
  simp [insertConstant, insertReal, redraw, clip_val hx]

lemma insertConstant_else (v : CoeffVector d) (x : ℝ) (i : Axis d) (hi : i ≠ constantAxis d) :
    insertConstant (v,x) i = v i := by simp [insertConstant, insertReal, redraw, hi]

lemma insertPair_value (k : Fin d) (v : CoeffVector d) {z : ℝ × ℝ} (hz : Rare.inBox z) :
    (insertPair k (v,z) (constantAxis d) : ℝ) = z.2 ∧
    (insertPair k (v,z) (linearAxis k) : ℝ) = z.1 := by
  refine ⟨insertConstant_value _ hz.2, ?_⟩
  have hk : linearAxis k ≠ constantAxis d := by simp [linearAxis,constantAxis]
  simp [insertPair, insertConstant_else _ _ _ hk, insertReal, redraw, clip_val hz.1]

lemma insertPair_else (k : Fin d) (v : CoeffVector d) (z : ℝ × ℝ) (i : Axis d)
    (hi : i ≠ constantAxis d) (hj : i ≠ linearAxis k) :
    insertPair k (v,z) i = v i := by
  simp [insertPair, insertConstant_else _ _ _ hi, insertReal, redraw,hj]

end BerryTabor.Probe
