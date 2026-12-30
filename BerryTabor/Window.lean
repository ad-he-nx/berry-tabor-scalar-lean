module

public import BerryTabor.Core

@[expose] public section


/-!
A label can only affect the translated test for origins in a short interval.
We charge in the unfolded coordinate. No global bound on the Weyl density is used.
-/

noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

namespace Band
variable (B : Band)

def window (R ε y : ℝ) : Set ℝ :=
  B.F ⁻¹' Icc (B.F y - R*ε) (B.F y + R*ε)

def cost (R ε y : ℝ) : ℝ → ℝ :=
  (B.window R ε y).indicator 1

def rate (R : ℝ) : ℝ := (B.hi - B.lo)⁻¹ * (2 * R)

lemma rate_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ B.rate R := by
  have := sub_pos.mpr B.lt
  unfold rate
  positivity

lemma cost_nonneg (R ε y e : ℝ) : 0 ≤ B.cost R ε y e :=
  indicator_nonneg (fun _ _ => zero_le_one) e

lemma cost_one {R ε y e : ℝ} (hε : 0 < ε)
    (hy : |(B.F y - B.F e) / ε| ≤ R) : B.cost R ε y e = 1 := by
  rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, abs_le] at hy
  exact indicator_of_mem (show e ∈ B.window R ε y from ⟨by linarith, by linarith⟩) _

lemma cost_integrable (R ε y : ℝ) : Integrable (B.cost R ε y) B.μ :=
  (integrable_const _).indicator (B.mono.measurable measurableSet_Icc)

lemma cost_integral_le {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (y : ℝ) :
    (∫ e, B.cost R ε y e ∂B.μ) ≤ B.rate R * ε := by
  let S := Icc (B.F y - R*ε) (B.F y + R*ε)
  have hs : MeasurableSet S := measurableSet_Icc
  have h : B.μ (B.window R ε y) ≤
      ENNReal.ofReal ((B.hi-B.lo)⁻¹) * volume S := by
    change B.μ (B.F ⁻¹' S) ≤ _
    rw [← Measure.map_apply B.mono.measurable hs, B.uniform,
      uniformBand, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self S) _
  have hx : volume S = ENNReal.ofReal (2*R*ε) := by
    unfold S
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hx, ← ENNReal.ofReal_mul (by exact inv_nonneg.mpr (sub_nonneg.mpr B.lt.le))] at h
  have hm : MeasurableSet (B.window R ε y) := B.mono.measurable hs
  rw [cost, integral_indicator_one hm, measureReal_def]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
  have : 0 < B.hi - B.lo := sub_pos.mpr B.lt
  rw [ENNReal.toReal_ofReal (by positivity), rate, ← mul_assoc]

lemma sum_cost_integrable {ι : Type*} (s : Finset ι) (x : ι → ℝ) (R ε : ℝ) :
    Integrable (fun e => ∑ i ∈ s, B.cost R ε (x i) e) B.μ :=
  integrable_finsetSum _ fun _ _ => B.cost_integrable _ _ _

lemma sum_cost_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    (∫ e, ∑ i ∈ s, B.cost R ε (x i) e ∂B.μ) ≤
      s.card * (B.rate R * ε) := by
  rw [integral_finsetSum _ fun _ _ => B.cost_integrable _ _ _]
  simpa using Finset.sum_le_sum (s := s) (fun i _ => B.cost_integral_le hR hε (x i))

end Band
end BerryTabor
