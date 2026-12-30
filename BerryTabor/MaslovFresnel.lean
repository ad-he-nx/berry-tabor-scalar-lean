module

public import BerryTabor.StationaryEvolution

@[expose] public section


/-! # Exact phase of the complex Gaussian prefactor in even dimension -/
noncomputable section
namespace BerryTabor.Canonical.Maslov
open Real Stationary
open Complex hiding exp continuous_exp

theorem scalar_fresnel {h q : ℝ} (hh : 0 < h) (hq : q = -1 ∨ q = 1) :
    ((π:ℂ) / (-I * π * q / h)) ^ (1 / 2 : ℂ) =
    Complex.exp ((Real.log h : ℂ) / 2) * Complex.exp (((π/4*q : ℝ) : ℂ) * I) := by
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let z := (π:ℂ) / (-I * π * q / h)
  have he : ‖z‖ = h ∧ z.arg = π/2*q := by
    rcases hq with hq | hq
    · have ha : z = -I * h := by
        dsimp only [z]
        rw [hq]
        push_cast
        field_simp
        ring_nf
        simp
      rw [ha, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos hh, arg_mul_real hh, arg_neg_I, hq, mul_neg_one]
      exact ⟨rfl,rfl⟩
    · have ha : z = I * h := by
        dsimp only [z]
        rw [hq]
        push_cast
        field_simp
        ring_nf
        simp
      rw [ha, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos hh, arg_mul_real hh, arg_I, hq, mul_one]
      exact ⟨rfl,rfl⟩
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (he.1.trans_ne hh.ne')
  rw [cpow_def_of_ne_zero hz, Complex.log, he.1, he.2, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fresnel {d : ℕ} (q : Fin (d+d) → ℝ) (hq : ∀ i, q i = -1 ∨ q i = 1)
    {h : ℝ} (hh : 0 < h) :
    prefactor (width q h) =
      (h:ℂ)^d * (Circle.exp (π/4 * ∑ i, q i) : ℂ) := by
  simp only [prefactor, width, fun i => scalar_fresnel hh (hq i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_nat_mul, ← Complex.exp_sum, Circle.coe_exp, ← Finset.sum_mul,
    ← Complex.ofReal_sum, ← Finset.mul_sum]
  have he : ((d+d:ℕ) : ℂ) * ((Real.log h : ℂ)/2) = (d:ℂ) * (Real.log h : ℂ) := by
    push_cast
    ring
  rw [he, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hh]

end BerryTabor.Canonical.Maslov
