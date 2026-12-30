module

public import BerryTabor.SimpleScale
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-!
# An integrable majorant for changes in the local scale

Using a strictly positive integrable function avoids requiring a global
lower or upper bound for the density. The threshold may depend on e.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

def kernel (x : ℝ) : ℝ := (1 + x^2)⁻¹
lemma kernel_pos (x : ℝ) : 0 < kernel x := by unfold kernel; positivity

def envelope (X : Spectrum) (ε e : ℝ) : ℝ :=
  ∑ i, kernel ((X.level i - e)/ε)

lemma envelope_nonneg (X : Spectrum) (ε e : ℝ) : 0 ≤ envelope X ε e :=
  Finset.sum_nonneg fun _ _ => (kernel_pos _).le

lemma envelope_integrable (X : Spectrum) {ε : ℝ} (hε : 0 < ε) :
    Integrable (envelope X ε) volume :=
  integrable_finsetSum _ (fun i _ =>
    (integrable_comp_sub_left (fun x => kernel (x/ε)) (X.level i)).mpr
      (integrable_inv_one_add_sq.comp_div hε.ne'))

lemma envelope_integral (X : Spectrum) {ε : ℝ} (hε : 0 < ε) :
    (∫ e, envelope X ε e) = ε * X.size * ∫ t : ℝ, kernel t := by
  have hi (i : X.Label) : Integrable (fun e => kernel ((X.level i - e) / ε)) volume :=
    (integrable_comp_sub_left (fun x => kernel (x/ε)) (X.level i)).mpr
      (integrable_inv_one_add_sq.comp_div hε.ne')
  unfold envelope
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (y : ℝ) : (∫ e : ℝ, kernel ((y-e)/ε)) = ε * ∫ t : ℝ, kernel t := by
    rw [integral_sub_left_eq_self (fun x => kernel (x/ε)) volume y,
      Measure.integral_comp_div, abs_of_pos hε, smul_eq_mul]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Spectrum.size]
  ring

lemma eventually_close_factor (p : Test) {s : ℕ → ℝ} {w : ℝ}
    (ht : Tendsto s atTop (𝓝 w)) (hw : 0 < w) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : ℝ,
      w * |p.factor (w*x) - p.factor (s n*x)| ≤ δ * kernel x := by
  obtain ⟨R,hR,ho⟩ := p.exists_radius
  let T := 2*R/w
  have hT : 0 < T := by unfold T; positivity
  have hTw : T * w = 2*R := div_mul_cancel₀ _ hw.ne'
  have hk := kernel_pos T
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuous_iff.mp p.factor_uniform
    (δ * kernel T / w) (by positivity)
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hw)),
    (Metric.tendsto_nhds.mp ht) (η/T) (by positivity)] with n hn hs
  change w/2 < s n at hn
  rw [Real.dist_eq, abs_sub_comm] at hs
  intro x
  by_cases hx : |x| ≤ T
  · have hb : kernel T ≤ kernel x := by
      unfold kernel
      exact inv_anti₀ (by positivity) (by
        nlinarith [sq_abs x, abs_nonneg x])
    have hd' : dist (w*x) (s n*x) < η := by
      rw [Real.dist_eq, ← sub_mul, abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        ((lt_div_iff₀ hT).mp hs)
    have hu' := hu hd'
    rw [Real.dist_eq, lt_div_iff₀ hw, mul_comm _ w] at hu'
    exact hu'.le.trans (mul_le_mul_of_nonneg_left hb hd.le)
  · have hx' := lt_of_not_ge hx
    have hs' : 0 < s n := by linarith
    have h1 : R < |w*x| := by
      rw [abs_mul, abs_of_pos hw]
      nlinarith
    have h2 : R < |s n*x| := by
      rw [abs_mul, abs_of_pos hs']
      nlinarith
    rw [ho _ h1, ho _ h2, sub_self, abs_zero, mul_zero]
    exact mul_nonneg hd.le (kernel_pos _).le

theorem eventually_close_weighted (p : Test) (e : ℝ) {s : ℕ → ℝ} {w : ℝ}
    (ht : Tendsto s atTop (𝓝 w)) (hw : 0 ≤ w) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ X ε,
      |weightedTest p X ε w e - weightedTest p X ε (s n) e| ≤
        |w-s n| + δ * envelope X ε e := by
  have hh : ∀ᶠ n in atTop, ∀ x : ℝ,
      w * |p.factor (w*x) - p.factor (s n*x)| ≤ δ * kernel x := by
    rcases hw.eq_or_lt with rfl | hw
    · exact .of_forall fun _ x => by rw [zero_mul]; exact mul_nonneg hd.le (kernel_pos _).le
    exact eventually_close_factor p ht hw hd
  filter_upwards [hh] with n hn
  intro X ε
  let a := linearTest p X ε w e
  let b := linearTest p X ε (s n) e
  have h1 : |w*b - s n*b| ≤ |w-s n| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (linearTest_mem _ _ _ _ _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (linearTest_mem _ _ _ _ _).2
  have h2 : |w*a - w*b| ≤ δ * envelope X ε e := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    apply (mul_le_mul_of_nonneg_left (Rare.prod_distance _ _ _
      (fun _ => p.factor_mem _) (fun _ => p.factor_mem _)) hw).trans
    unfold envelope
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hn _
  exact (abs_sub_le (w*a) (w*b) (s n*b)).trans ((add_le_add h2 h1).trans_eq (add_comm _ _))

end BerryTabor
