module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Rapid Fourier decay from smoothness on an angle torus

Translate by one half-period of a nonzero Fourier character. A finite
difference of the symbol doubles its Fourier coefficient in norm, while its
derivatives of one lower order are bounded by the step length times the
derivative bound. Iteration gives arbitrary polynomial decay.
-/

noncomputable section

namespace BerryTabor.Matching

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Passing to a finite difference costs one derivative. -/
theorem derivative_of_difference {f : V → ℂ} {n : ℕ} {A : ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (hb : ∀ x, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ A)
    (t : V) :
    ContDiff ℝ n (fun x => f (x + t) - f x) ∧
    ∀ x, ‖iteratedFDeriv ℝ n (fun x => f (x + t) - f x) x‖ ≤ A * ‖t‖ := by
  have hn : (n : WithTop ℕ∞) < ↑(n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
  have h₀ := hf.of_le hn.le
  have h₁ : ContDiff ℝ n (fun x => f (x + t)) :=
    h₀.comp (contDiff_id.add contDiff_const)
  refine ⟨h₁.sub h₀, fun x => ?_⟩
  change ‖iteratedFDeriv ℝ n ((fun z => f (z + t)) - f) x‖ ≤ _
  rw [iteratedFDeriv_sub h₁ h₀, Pi.sub_apply, iteratedFDeriv_comp_add_right]
  have hder : ∀ y, ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ A := by
    intro y
    rw [norm_fderiv_iteratedFDeriv]
    exact hb y
  have h := (convex_univ (𝕜 := ℝ) (E := V)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable_iteratedFDeriv hn y) (fun y _ => hder y)
    (Set.mem_univ x) (Set.mem_univ (x + t))
  simpa only [add_sub_cancel_left] using h

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd G]
  (μ : Measure G) [μ.IsAddRightInvariant] [IsProbabilityMeasure μ]

/-- Difference by a half-period multiplies the coefficient by −2. -/
theorem difference_integral {χ f : G → ℂ} (hχ : Continuous χ) (hf : Continuous f) (t : G)
    (ht : ∀ y, χ (y + t) = -χ y) :
    (∫ y, χ y * (f (y + t) - f y) ∂μ) = -2 * (∫ y, χ y * f y ∂μ) := by
  have hf₀ : Integrable (fun y => χ y * f y) μ :=
    (hχ.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf₁ : Integrable (fun y => χ y * f (y + t)) μ :=
    (hχ.mul (hf.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htrans : (∫ y, χ y * f (y + t) ∂μ) = -(∫ y, χ y * f y ∂μ) := by
    conv_rhs => rw [← integral_add_right_eq_self (fun y => χ y * f y) t, ← integral_neg]
    apply integral_congr_ae
    exact .of_forall fun y => by simp [ht]
  simp_rw [mul_sub]
  rw [integral_sub hf₁ hf₀, htrans]
  ring

/-- Finite-difference estimate for a symbol on a compact quotient of a
Euclidean space. The measure is normalized Haar measure. -/
theorem half_period_estimate (π : V →+ G) (hπ : Function.Surjective π)
    {χ : G → ℂ} (hχ : Continuous χ) (hunit : ∀ y, ‖χ y‖ = 1)
    (t : V) (ht : ∀ y, χ (y + π t) = -χ y) (n : ℕ) {f : G → ℂ} {A : ℝ}
    (hf : Continuous f) (hq : ContDiff ℝ n (f ∘ π))
    (hb : ∀ x, ‖iteratedFDeriv ℝ n (f ∘ π) x‖ ≤ A) :
    ‖∫ y, χ y * f y ∂μ‖ * 2 ^ n ≤ A * ‖t‖ ^ n := by
  induction n generalizing f A with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, mul_one]
    have hbound : ∀ᵐ y ∂μ, ‖χ y * f y‖ ≤ A := by
      apply Filter.Eventually.of_forall
      intro y
      obtain ⟨x, rfl⟩ := hπ y
      rw [norm_mul, hunit, one_mul]
      simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using hb x
    simpa using norm_integral_le_of_norm_le_const hbound
  | succ n ih =>
    let g (y : G) := f (y + π t) - f y
    have hg : Continuous g := (hf.comp (continuous_id.add continuous_const)).sub hf
    have he : g ∘ π = fun x => (f ∘ π) (x + t) - (f ∘ π) x := by
      ext x
      simp [g]
    obtain ⟨hg₀, hg₁⟩ := derivative_of_difference hq hb t
    rw [← he] at hg₀ hg₁
    have hi := ih hg hg₀ hg₁
    unfold g at hi
    rw [difference_integral μ hχ hf _ ht, norm_mul, norm_neg, Complex.norm_ofNat] at hi
    rw [pow_succ, pow_succ ‖t‖]
    linarith

/-- Fourier decay for a torus presented with angles of period 2π. The
character translation identity uses the negative Fourier convention. -/
theorem fourier_decay (π : V →+ G) (hπ : Function.Surjective π)
    {χ : G → ℂ} (hχ : Continuous χ) (hunit : ∀ y, ‖χ y‖ = 1)
    (k : V) (hk : k ≠ 0)
    (hchar : ∀ y t, χ (y + π t) =
       Complex.exp (-(inner ℝ k t : ℂ) * Complex.I) * χ y)
    (n : ℕ) {f : G → ℂ} {A : ℝ} (hf : Continuous f)
    (hq : ContDiff ℝ n (f ∘ π)) (hb : ∀ x, ‖iteratedFDeriv ℝ n (f ∘ π) x‖ ≤ A) :
    ‖∫ y, χ y * f y ∂μ‖ * ‖k‖ ^ n ≤ A * (Real.pi / 2) ^ n := by
  have hkp := norm_pos_iff.mpr hk
  let t := (Real.pi / ‖k‖ ^ 2) • k
  have he : inner ℝ k t = Real.pi := by
    unfold t
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ hkp.ne')]
  have ht (y : G) : χ (y + π t) = -χ y := by
    rw [hchar, he, neg_mul, Complex.exp_neg_pi_mul_I, neg_one_mul]
  have hnorm : ‖t‖ * ‖k‖ = Real.pi := by
    unfold t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
      ← sq, div_mul_cancel₀ _ (pow_ne_zero _ hkp.ne')]
  have h := half_period_estimate μ π hπ hχ hunit t ht n hf hq hb
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← hnorm, mul_pow]
  convert mul_le_mul_of_nonneg_right h (pow_nonneg hkp.le n) using 1 <;> ring

end BerryTabor.Matching
