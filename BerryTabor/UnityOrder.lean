module

public import BerryTabor.UnityBracket

@[expose] public section


/-! # Temperate growth and properness for arbitrary positive real order -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}


theorem symbolWeight_temperate (d : ℕ) (hr : 0 ≤ r) : Temperate (symbolWeight (d := d) r) := by
  obtain ⟨N,hN⟩ := exists_nat_gt r
  let C := inverseCost d * directCost d
  have hc : 0 < C := mul_pos (inverseCost_pos _) (directCost_pos _)
  refine ⟨symbolWeight_pos r,C ^ r,N,(Real.rpow_pos_of_pos hc _).le,?_⟩
  intro ξ η
  have he : 1 + ‖η‖ ≤ (1 + ‖η-ξ‖) * (1 + ‖ξ‖) := by
    have hu := norm_add_le (η-ξ) ξ
    rw [sub_add_cancel] at hu
    nlinarith [mul_nonneg (norm_nonneg (η-ξ)) (norm_nonneg ξ)]
  have hb : bracket η ≤ C * (1 + ‖η-ξ‖) * bracket ξ := by
    refine (bracket_le_sup η).trans ?_
    have hp := inverseCost_pos d
    calc
      _ ≤ inverseCost d * ((1 + ‖η-ξ‖) * (directCost d * bracket ξ)) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (sup_le_bracket ξ)
          (by positivity))) hp.le
      _ = _ := by unfold C; ring
  have hp := bracket_pos ξ
  refine (Real.rpow_le_rpow (bracket_pos η).le hb hr).trans ?_
  rw [Real.mul_rpow (by positivity) hp.le,Real.mul_rpow hc.le (by positivity)]
  have h := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1 + ‖η-ξ‖ from le_add_of_nonneg_right (norm_nonneg _)) hN.le
  rw [Real.rpow_natCast] at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hc _).le)
    (symbolWeight_pos _ _).le

theorem proper_of_elliptic (hr : 0 < r) {g : Point d → ℝ} {C c : ℝ} (hC : 0 ≤ C)
    (he : ∀ ξ, symbolWeight r ξ ≤ C * (g ξ + c)) (R : ℝ) :
    Bornology.IsBounded (g ⁻¹' Iic R) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨directCost d * (C * (R + c)) ^ r⁻¹,?_⟩
  intro ξ hξ
  have hh : symbolWeight r ξ ≤ C * (R + c) :=
    (he ξ).trans (mul_le_mul_of_nonneg_left (add_le_add_left hξ _) hC)
  have hw := Real.rpow_le_rpow (symbolWeight_pos r ξ).le hh (inv_pos.mpr hr).le
  rw [symbolWeight,Real.rpow_rpow_inv (bracket_pos _).le hr.ne'] at hw
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ((le_add_of_nonneg_left zero_le_one).trans (sup_le_bracket ξ)).trans
    (mul_le_mul_of_nonneg_left hw (directCost_pos d).le)

end BerryTabor.Toroidal.FourierLocal
