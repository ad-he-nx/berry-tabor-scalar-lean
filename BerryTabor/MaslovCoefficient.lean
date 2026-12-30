module

public import BerryTabor.MaslovDiagonal

@[expose] public section


/-!
# Shear coefficients from the intrinsic lift

The real graph argument lifts the same circle element as the squared
Gauss determinant. Consequently its discrepancy from the lift on the
angle cover gives a fourth root of unity. Both the stationary transition
phase and the angle holonomy are computed from this single lift.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Real
open scoped Matrix ComplexConjugate

theorem exp_double_arg {z : ℂ} (hz : z ≠ 0) :
    (Circle.exp (2*z.arg) : ℂ) = z / conj z := by
  have he : (‖z‖ : ℂ) * (Circle.exp z.arg : ℂ) = z := Complex.norm_mul_exp_arg_mul_I z
  conv_rhs => rw [← he]
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
    Circle.coe_inv, div_inv_eq_mul, two_mul, Circle.exp_add, Circle.coe_mul]

variable {ι : Type*} [Fintype ι]

theorem exp_graphArg (t : ℝ) (u : ι → ℝ) :
    (Circle.exp (2*graphArg t u) : ℂ) = (∏ i, factor t (u i)) / conj (∏ i, factor t (u i)) := by
  rw [map_prod, ← Finset.prod_div_distrib, graphArg, Finset.mul_sum,
    Circle.coe_exp, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => exp_double_arg (factor_ne _ _)

variable [DecidableEq ι] {A B : Matrix ι ι ℝ} {t s : ℝ} {u : ι → ℝ}

omit [Fintype ι] in
theorem diagonal_factor (t : ℝ) (u : ι → ℝ) :
    complexFrame (diagonal (fun i => 1-t*u i)) (diagonal u) =
      diagonal (fun i => factor t (u i)) := by
  ext i j : 2
  by_cases he : i = j
  · subst j
    simp [complexFrame, factor]
  · simp [complexFrame, diagonal_apply_ne _ he]

theorem Normal.exponential (N : Normal A B t u) :
    (Circle.exp (2*graphArg t u) : ℂ) = raw A B := by
  rw [congrArg₂ raw N.config N.momentum, raw_change _ _ _ _ N.left N.right, raw, diagonal_factor,
    det_diagonal, exp_graphArg]

theorem Normal.coefficient_fourth (N : Normal A B t u) {F : ℝ}
    (hF : (Circle.exp F : ℂ) = raw A B) : coefficient F t u ^ 4 = 1 := by
  rw [coefficient, ← Circle.exp_natCast_mul]
  have he : Circle.exp F = Circle.exp (2*graphArg t u) := Circle.ext (hF.trans N.exponential.symm)
  rw [show (4 : ℕ) * ((F - 2*graphArg t u)/4) = F - 2*graphArg t u by push_cast; ring,
    Circle.exp_sub, he, div_self']

/-- Joint conclusion for two regular projections in the same configuration
coordinates. The same F is used on both sides. -/
theorem shear_signature (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    (hs : (A+s • B).det ≠ 0) (hne : s-t ≠ 0) {F : ℝ}
    (hF : (Circle.exp F : ℂ) = raw A B) :
    ∃ u : ι → ℝ, Nonempty (Normal A B t u) ∧
      Nonempty (Normal A B s (shifted t s ∘ u)) ∧
      coefficient F t u ^ 4 = 1 ∧ coefficient F s (shifted t s ∘ u) ^ 4 = 1 ∧
      coefficient F s (shifted t s ∘ u) =
        coefficient F t u * Circle.exp (π / 4 * relativeSignature t s u) := by
  obtain ⟨u, ⟨N⟩⟩ := h.normal ht
  obtain ⟨N'⟩ := N.shift hs
  exact ⟨u, ⟨N⟩, ⟨N'⟩, N.coefficient_fourth hF, N'.coefficient_fourth hF,
    coefficient_jump F t s u hne (N.regular hs)⟩

end BerryTabor.Canonical.Maslov
