module

public import BerryTabor.RareWindow

@[expose] public section


/-!
# A two-dimensional small-window bound by slicing

Use v as the first coordinate, u as the second. After freezing the other
coefficients, two hits restrict v to an interval of radius O(t/(Aδ)).
For each fixed v the remaining interval of u has radius O(t/A).
This gives the area bound directly, without a change-of-variables theorem.
-/

open Filter MeasureTheory Set

noncomputable section

namespace BerryTabor.Rare

/-- Each coordinate of the exposed block has a bounded density on [-1,1].
Only the corresponding interval bound is needed. -/
structure CoefficientLaw (μ : Measure ℝ) (L : ℝ) : Prop where
  bounded : IntervalBound μ L
  supported : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1

def inBox (x : ℝ × ℝ) : Prop := x.1 ∈ Icc (-1 : ℝ) 1 ∧ x.2 ∈ Icc (-1 : ℝ) 1

section Slicing

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ}

/-- Diameter estimates in one direction and on the transverse slices
give a product bound even if the slices have different centers. -/
theorem measure_by_slices (hL : 0 ≤ L) (hv : CoefficientLaw μ L) (hu : CoefficientLaw ν L)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hproj : ∀ x ∈ s, inBox x → ∀ y ∈ s, inBox y → |x.1 - y.1| ≤ R)
    (hfib : ∀ x ∈ s, inBox x → ∀ y ∈ s, inBox y → x.1 = y.1 → |x.2 - y.2| ≤ r) :
    (μ.prod ν).real s ≤ (L * R) * (L * r) := by
  let f (v u : ℝ) := s.indicator (fun _ => (1 : ℝ)) (v,u)
  have hn (v u : ℝ) : 0 ≤ f v u := indicator_nonneg (fun _ _ => zero_le_one) _
  have mem (v u : ℝ) (h : 0 < f v u) : (v,u) ∈ s := by
    by_contra he
    simp [f, he] at h
  have heq : (μ.prod ν).real s = ∫ v, ∫ u, f v u ∂ν ∂μ := by
    rw [← integral_indicator_one hs]
    exact integral_prod _ ((integrable_const (1 : ℝ)).indicator hs)
  rw [heq]
  by_cases hp : 0 < ∫ v, ∫ u, f v u ∂ν ∂μ
  · obtain ⟨v₀,hv₀,hp₀⟩ := integral_positive_witness hv.supported hp
    obtain ⟨u₀,hu₀,h₀⟩ := integral_positive_witness hu.supported hp₀
    have hc := hv.bounded v₀ R hR
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (mul_nonneg hL hr))
    refine integral_le_on_support (mul_nonneg hL hr) measurableSet_Icc
      (fun v => integral_nonneg (hn v)) ?_
    filter_upwards [hv.supported] with v hv'
    intro hp'
    obtain ⟨u₁,hu₁,h₁⟩ := integral_positive_witness hu.supported hp'
    constructor
    · have h := hproj (v,u₁) (mem _ _ h₁) ⟨hv',hu₁⟩ (v₀,u₀) (mem _ _ h₀) ⟨hv₀,hu₀⟩
      change |v-v₀| ≤ R at h
      rw [abs_le] at h
      constructor <;> linarith
    · have hb := hu.bounded u₁ r hr
      have hb' : (∫ u, f v u ∂ν) ≤ ν.real (Icc (u₁-r) (u₁+r)) * 1 := by
        refine integral_le_on_support zero_le_one measurableSet_Icc (hn v) ?_
        filter_upwards [hu.supported] with u hu'
        intro hp''
        have hmem := mem v u hp''
        have hh := hfib (v,u) hmem ⟨hv',hu'⟩ (v,u₁) (mem _ _ h₁) ⟨hv',hu₁⟩ rfl
        change |u-u₁| ≤ r at hh
        rw [abs_le] at hh
        exact ⟨⟨by linarith, by linarith⟩, (indicator_of_mem hmem _).le⟩
      rw [mul_one] at hb'
      exact hb'.trans hb
  · exact (le_of_not_gt hp).trans (by positivity)

end Slicing

/-- Finite-difference control of the two test levels. The first is a small
perturbation of A(u + cv). Their difference is a small perturbation of Adv.
The normalized slope d/δ stays away from zero. -/
structure LinearPair (f g : ℝ × ℝ → ℝ) (A δ κ : ℝ) where
  c : ℝ
  d : ℝ
  c_bound : |c| ≤ 1
  d_bound : κ * δ ≤ |d|
  first : ∀ x, inBox x → ∀ y, inBox y →
    |(f x - f y) - A * ((x.2 - y.2) + c * (x.1 - y.1))| ≤
      A / 2 * (|x.2 - y.2| + |x.1 - y.1|)
  difference : ∀ x, inBox x → ∀ y, inBox y →
    |((g x - f x) - (g y - f y)) - A * d * (x.1 - y.1)| ≤
      (κ / 16) * A * δ * (|x.2 - y.2| + |x.1 - y.1|)

namespace LinearPair

variable {f g : ℝ × ℝ → ℝ} {A δ κ : ℝ} (P : LinearPair f g A δ κ)
    {e t : ℝ}

include P
lemma first_control (hA : 0 < A) {x y : ℝ × ℝ} (hx : x ∈ jointWindow f g e t)
    (hx' : inBox x) (hy : y ∈ jointWindow f g e t) (hy' : inBox y) :
    A * |x.2 - y.2| ≤ 4*t + 3*A*|x.1-y.1| := by
  have hf : |f x - f y| ≤ 2*t := by
    have h := hy.1
    rw [abs_sub_comm] at h
    exact (abs_sub_le _ e _).trans (by linarith only [hx.1, h])
  have hc := mul_le_mul_of_nonneg_right P.c_bound (abs_nonneg (x.1-y.1))
  rw [one_mul, ← abs_mul] at hc
  have h₁ := P.first x hx' y hy'
  rw [abs_le] at hf hc h₁
  have hh : |A * (x.2-y.2)| ≤ 2*t + A*|x.1-y.1| +
      A/2*(|x.2-y.2| + |x.1-y.1|) := by
    rw [abs_le]
    constructor <;> linarith only [hf,h₁, mul_le_mul_of_nonneg_left hc.1 hA.le,
      mul_le_mul_of_nonneg_left hc.2 hA.le]
  rw [abs_mul, abs_of_pos hA] at hh
  linarith only [hh]

lemma second_control (hA : 0 < A) (hδ : 0 < δ) (hu : δ ≤ 1) (hk : 0 < κ)
    (hk' : κ ≤ 1) (ht : 0 ≤ t) {x y : ℝ × ℝ} (hx : x ∈ jointWindow f g e t)
    (hx' : inBox x) (hy : y ∈ jointWindow f g e t) (hy' : inBox y) :
    |x.1 - y.1| ≤ (8*t) / (κ*A*δ) := by
  have hf := hx.1
  have hg := hx.2
  have hf' := hy.1
  have hg' := hy.2
  have h₂ := P.difference x hx' y hy'
  have hu₁ := P.first_control hA hx hx' hy hy'
  have hu₂ := mul_le_mul_of_nonneg_left hu₁ (mul_nonneg hk.le hδ.le)
  have he : |A * P.d * (x.1-y.1)| ≤
      4*t + κ/16 * A * δ * (|x.2-y.2| + |x.1-y.1|) := by
    rw [abs_le] at hf hg hf' hg' h₂ ⊢
    constructor <;> linarith only [hf,hg,hf',hg',h₂]
  rw [abs_mul, abs_mul, abs_of_pos hA] at he
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left P.d_bound hA.le) (abs_nonneg (x.1-y.1))
  have hkd := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hδ.le hk').trans hu) ht
  rw [le_div_iff₀ (by positivity)]
  linarith only [hd, he, hu₂, hkd, ht]

/-- Joint probability cost for two independent bounded-density coefficients. -/
theorem jointBound {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (hL : 0 ≤ L) (hv : CoefficientLaw μ L) (hu : CoefficientLaw ν L)
    (hA : 0 < A) (hδ : 0 < δ) (hu' : δ ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hf : Measurable f) (hg : Measurable g) :
    JointBound (μ.prod ν) f g A δ (32 * L ^ 2 / κ) := by
  intro e t ht
  have hproj := fun x hx hx' y hy hy' =>
    P.second_control (e := e) (x := x) (y := y) hA hδ hu' hk hk' ht hx hx' hy hy'
  have hfib : ∀ x ∈ jointWindow f g e t, inBox x →
      ∀ y ∈ jointWindow f g e t, inBox y → x.1 = y.1 → |x.2-y.2| ≤ 4*t/A := by
    intro x hx hx' y hy hy' hxy
    have hc := P.first_control hA hx hx' hy hy'
    rw [hxy, sub_self, abs_zero, mul_zero, add_zero] at hc
    rw [le_div_iff₀ hA, mul_comm]
    exact hc
  refine (measure_by_slices hL hv hu (jointWindow_measurable hf hg e t)
    (by positivity) (by positivity) hproj hfib).trans_eq ?_
  field_simp
  ring

end LinearPair

end BerryTabor.Rare
