module

public import BerryTabor.UnityOrder

@[expose] public section


/-! # Polynomial translation cost at arbitrary real symbol order -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}


theorem symbolWeight_growth (d : ℕ) (r : ℝ) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ ξ η : Point d,
      symbolWeight r (ξ+η) ≤ C * symbolWeight r ξ * (1+‖η‖)^k := by
  by_cases hr : 0 ≤ r
  · obtain ⟨C,k,hC,h⟩ := (symbolWeight_temperate d hr).growth
    refine ⟨k,C+1,by positivity,fun ξ η => ?_⟩
    have hu := h ξ (ξ+η)
    rw [add_sub_cancel_left,mul_right_comm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (symbolWeight_pos r ξ).le) (by positivity))
  obtain ⟨C,k,hC,h⟩ := (symbolWeight_temperate d (neg_nonneg.mpr (le_of_not_ge hr))).growth
  refine ⟨k,C+1,by positivity,fun ξ η => ?_⟩
  have hu := h (ξ+η) ξ
  have hi : ∀ x : Point d, symbolWeight (-r) x = 1 / symbolWeight r x :=
    fun x => (Real.rpow_neg (bracket_pos x).le _).trans (one_div _).symm
  rw [hi,hi,show ξ - (ξ + η) = -η by abel,norm_neg,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (symbolWeight_pos _ _) (symbolWeight_pos _ _),one_mul,mul_right_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (symbolWeight_pos r ξ).le) (by positivity))

end BerryTabor.Toroidal.FourierLocal
