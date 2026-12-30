module

public import BerryTabor.RareRatio
public import BerryTabor.RareWindow

@[expose] public section


/-!
# Stability of the projected density on an action slice

A nonzero endpoint weight produces a jump. We separate strips around the
two endpoint energies from the common-range inverse derivative estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Branch

variable {a b m D δ η W : ℝ} (B F : Branch a b m)

/-- The density of the image of action measure on the slice. -/
def slice := B.density (fun _ => 1)

lemma slice_nonneg (e : ℝ) : 0 ≤ B.slice e := B.density_nonneg (fun _ _ => zero_le_one) e

lemma slice_bound (e : ℝ) : B.slice e ≤ 1 / m :=
  B.density_bound zero_le_one (fun _ _ => le_rfl) e

lemma slice_measurable (hj : Measurable B.J) : Measurable B.slice :=
  B.density_measurable measurable_const hj

lemma slice_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (hj : Measurable B.J) :
    Integrable B.slice ν := by
  refine (integrable_const (1/m)).mono' (B.slice_measurable hj).aestronglyMeasurable
    (ae_of_all _ fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (B.slice_nonneg e)]
  exact B.slice_bound e

lemma slice_diff (e : ℝ) : |B.slice e - F.slice e| ≤ 1/m := by
  rw [abs_le]
  constructor <;> linarith only [B.slice_nonneg e, F.slice_nonneg e,
    B.slice_bound e, F.slice_bound e]

lemma common_range (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hf : ∀ x ∈ Icc a b, |B.f x - F.f x| ≤ δ)
    (hj : ∀ x ∈ Icc a b, |B.J x - F.J x| ≤ η)
    (hr : B.Regular D) {e : ℝ}
    (hb : e ∈ Icc (B.f a) (B.f b)) (hg : e ∈ Icc (F.f a) (F.f b)) :
    |B.slice e - F.slice e| ≤ (D * δ + η) / m^2 := by
  unfold slice
  rw [B.density_of_mem _ hb, F.density_of_mem _ hg]
  have hw : |(1 : ℝ) - 1| ≤ 0 := by simp
  have hc : |(1 : ℝ)| ≤ 1 := by simp
  simpa using abs_ratio_diff B.pos (B.lower _ (B.mem e)) (F.lower _ (F.mem e)) hw hc
    (B.jacobian_diff F hδ hD hf hj hr e e)

def strip (c δ m e : ℝ) := (Icc (c-δ) (c+δ)).indicator (fun _ => 1/m) e

lemma strip_nonneg {c e : ℝ} (hm : 0 < m) : 0 ≤ strip c δ m e :=
  indicator_nonneg (fun _ _ => by exact div_nonneg zero_le_one hm.le) _

lemma projection_pointwise (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hf : ∀ x ∈ Icc a b, |B.f x - F.f x| ≤ δ)
    (hj : ∀ x ∈ Icc a b, |B.J x - F.J x| ≤ η)
    (hr : B.Regular D) (e : ℝ) :
    |B.slice e - F.slice e| ≤
      (D * δ + η) / m^2 + strip (B.f a) δ m e + strip (B.f b) δ m e := by
  have h0 : 0 ≤ (D * δ + η) / m^2 := by positivity
  have hl := strip_nonneg (c := B.f a) (δ := δ) (e := e) B.pos
  have hu := strip_nonneg (c := B.f b) (δ := δ) (e := e) B.pos
  by_cases ha : e ∈ Icc (B.f a-δ) (B.f a+δ)
  · rw [strip, indicator_of_mem ha]
    linarith only [B.slice_diff F e,h0,hu]
  by_cases hb : e ∈ Icc (B.f b-δ) (B.f b+δ)
  · have he : strip (B.f b) δ m e = 1 / m := indicator_of_mem hb _
    rw [he]
    linarith only [B.slice_diff F e,h0,hl]
  refine le_trans (b := (D * δ + η) / m^2) ?_ (by linarith only [hl,hu])
  have ha' := abs_le.mp (hf a (left_mem_Icc.mpr B.endpoints))
  have hb' := abs_le.mp (hf b (right_mem_Icc.mpr B.endpoints))
  have he : e ∈ Icc (B.f a) (B.f b) ↔ e ∈ Icc (F.f a) (F.f b) := by
    rcases not_and_or.mp ha with ha | ha <;> rcases not_and_or.mp hb with hb | hb <;>
      simp only [mem_Icc] <;> constructor <;> intro hy <;> constructor <;> linarith
  by_cases h : e ∈ Icc (B.f a) (B.f b)
  · exact B.common_range F hδ hD hf hj hr h (he.mp h)
  · unfold slice
    rw [B.density_of_notMem _ h, F.density_of_notMem _ (mt he.mpr h), sub_self, abs_zero]
    exact h0

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma strip_integral (hint : IntervalBound ν W) (hm : 0 < m) (hδ : 0 ≤ δ) (c : ℝ) :
    (∫ e, strip c δ m e ∂ν) ≤ W * δ * (1/m) := by
  unfold strip
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hint c δ hδ) (by positivity)

theorem projection_integral (hint : IntervalBound ν W)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hf : ∀ x ∈ Icc a b, |B.f x - F.f x| ≤ δ)
    (hj : ∀ x ∈ Icc a b, |B.J x - F.J x| ≤ η)
    (hr : B.Regular D) :
    (∫ e, |B.slice e - F.slice e| ∂ν) ≤ (D * δ + η) / m^2 + 2 * W * δ / m := by
  have hs (c : ℝ) : Integrable (strip c δ m) ν :=
    (integrable_const _).indicator measurableSet_Icc
  have hc : Integrable (fun _ => (D * δ + η) / m^2) ν := integrable_const _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hc.add (hs (B.f a))).add (hs (B.f b)))
    (ae_of_all _ (B.projection_pointwise F hδ hη hD hf hj hr))).trans ?_
  rw [integral_add' (hc.add (hs (B.f a))) (hs (B.f b)), integral_add' hc (hs (B.f a)),
    integral_const, probReal_univ, one_smul]
  refine (add_le_add (add_le_add (le_refl _) (strip_integral hint B.pos hδ (B.f a)))
    (strip_integral hint B.pos hδ (B.f b))).trans_eq ?_
  ring

end BerryTabor.Rare.Branch
