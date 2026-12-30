module

public import BerryTabor.MatchingDecay
public import BerryTabor.MatchingFourier

@[expose] public section


/-!
# Bounds for a column of a finite normal form

At a fixed site and shift, let q j be the j-th intermediate coefficient at
the Weyl midpoint before applying the homological solve at that order. Each
is the Fourier coefficient of a smooth angular symbol. The results here
yield the weighted estimate and support conditions used in `NormalForm`.
-/

noncomputable section

namespace BerryTabor.Matching

open Finset MeasureTheory

/-- At fixed cutoff δ the inverse divisor loses at most τ powers of the
frequency, so rapid Fourier decay is preserved. -/
theorem generator_weight {δ r ξ χ A : ℝ} {q : ℂ} (n τ : ℕ)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hχ : |χ| ≤ 1) (hz : |ξ| * r ^ τ ≤ δ → χ = 0)
    (hb : ‖q‖ * r ^ (τ + n) ≤ A) : ‖generator q ξ χ‖ * r ^ n ≤ A / δ := by
  apply (le_div_iff₀ hδ).mpr
  by_cases hx : |ξ| * r ^ τ ≤ δ
  · have hA : 0 ≤ A := le_trans (by positivity) hb
    simpa [generator, hz hx] using hA
  have hp : 0 < |ξ| := by
    by_contra! h
    exact hx ((mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hr _)).trans hδ.le)
  calc
    _ ≤ ‖generator q ξ χ‖ * r ^ n * (|ξ| * r ^ τ) :=
      mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)
    _ = ‖q‖ * r ^ (τ + n) * |χ| := by
      rw [generator, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, pow_add]
      field_simp
    _ ≤ ‖q‖ * r ^ (τ + n) := mul_le_of_le_one_right (by positivity) hχ
    _ ≤ A := hb

/-- Combine the nonconstant Fourier terms over a finite list of orders.
This is the support and decay needed in the quasimode estimate. -/
theorem column_control (s : Finset ℕ) (n τ : ℕ) {δ r h ξ χ : ℝ}
    (hr : 0 ≤ r) (hh : 0 < h) (hh' : h ≤ 1) (hχ : χ ∈ Set.Icc (0 : ℝ) 1)
    (hz : ξ = 0 → χ = 0) (ho : 2 * δ < |ξ| * r ^ τ → χ = 1)
    (q : ℕ → ℂ) (A : ℕ → ℝ) (hb : ∀ j ∈ s, ‖q j‖ * r ^ n ≤ A j)
    (a : ℂ) (ha : a = ∑ j ∈ s, (h : ℂ) ^ j *
      (q j - Complex.I * (ξ : ℂ) * generator (q j) ξ χ)) :
    (a ≠ 0 → |ξ| * r ^ τ ≤ 2 * δ) ∧ ‖a‖ * r ^ n ≤ ∑ j ∈ s, A j := by
  simp_rw [homological_identity _ ξ χ hz] at ha
  constructor
  · intro hn
    by_contra! h
    exact hn (by rw [ha, ho h]; simp)
  · rw [ha]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)).trans
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    apply le_trans _ (hb j hj)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hh.le, norm_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hχ.2)]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hχ.2)) (pow_le_one₀ hh.le hh' : h ^ j ≤ 1)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ hχ.1))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd G]
  (μ : Measure G) [μ.IsAddRightInvariant] [IsProbabilityMeasure μ]

/-- At each nonzero lattice direction the needed bound follows from a
uniform angular derivative bound. All symbols are evaluated at the same
midpoint for this direction. -/
theorem column_control_of_smooth (π : V →+ G) (hπ : Function.Surjective π)
    {ψ : G → ℂ} (hψ : Continuous ψ) (hunit : ∀ y, ‖ψ y‖ = 1)
    (k : V) (hk : k ≠ 0)
    (hchar : ∀ y t, ψ (y + π t) =
       Complex.exp (-(inner ℝ k t : ℂ) * Complex.I) * ψ y)
    (s : Finset ℕ) (n τ : ℕ) {δ h ξ χ : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1) (hχ : χ ∈ Set.Icc (0 : ℝ) 1)
    (hz : ξ = 0 → χ = 0) (ho : 2 * δ < |ξ| * ‖k‖ ^ τ → χ = 1)
    (f : ℕ → G → ℂ) (A : ℕ → ℝ)
    (hf : ∀ j ∈ s, Continuous (f j))
    (hq : ∀ j ∈ s, ContDiff ℝ n (f j ∘ π))
    (hb : ∀ j ∈ s, ∀ x, ‖iteratedFDeriv ℝ n (f j ∘ π) x‖ ≤ A j)
    (q : ℕ → ℂ) (hcoef : ∀ j ∈ s, q j = ∫ y, ψ y * f j y ∂μ)
    (a : ℂ) (ha : a = ∑ j ∈ s, (h : ℂ) ^ j *
      (q j - Complex.I * (ξ : ℂ) * generator (q j) ξ χ)) :
    (a ≠ 0 → |ξ| * ‖k‖ ^ τ ≤ 2 * δ) ∧
      ‖a‖ * ‖k‖ ^ n ≤ ∑ j ∈ s, A j * (Real.pi / 2) ^ n := by
  apply column_control s n τ (norm_nonneg _) hh hh' hχ hz ho q _ _ a ha
  intro j hj
  rw [hcoef j hj]
  exact fourier_decay μ π hπ hψ hunit k hk hchar n (hf j hj) (hq j hj) (hb j hj)

end BerryTabor.Matching
