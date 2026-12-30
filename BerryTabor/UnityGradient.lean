module

public import BerryTabor.UnityOrder

@[expose] public section


/-! # The differential of a positive-order elliptic weight -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}


theorem bracket_differentiable (d : ℕ) : Differentiable ℝ (bracket (d := d)) := by
  intro ξ
  have hp : (1:ℝ) + ‖(coord d).symm ξ‖ ^ 2 ≠ 0 := by positivity
  exact (((coord d).symm.hasFDerivAt.norm_sq.const_add 1).sqrt hp).differentiableAt

theorem bracket_bound (ξ : Point d) :
    ‖fderiv ℝ bracket ξ‖ ≤ ‖(coord d).symm.toContinuousLinearMap‖ := by
  have hp : (1:ℝ) + ‖(coord d).symm ξ‖ ^ 2 ≠ 0 := by positivity
  have hd := ((coord d).symm.hasFDerivAt.norm_sq.const_add 1).sqrt hp
  have hb := bracket_pos ξ
  let L := (innerSL ℝ ((coord d).symm ξ)).comp (coord d).symm.toContinuousLinearMap
  have ha : ‖L‖ ≤ bracket ξ * ‖(coord d).symm.toContinuousLinearMap‖ := by
    refine L.opNorm_le_bound (by positivity) ?_
    intro y
    rw [mul_assoc]
    exact (norm_inner_le_norm (𝕜 := ℝ) ((coord d).symm ξ) ((coord d).symm y)).trans
      (mul_le_mul (euclidean_le _) ((coord d).symm.toContinuousLinearMap.le_opNorm _)
        (norm_nonneg _) hb.le)
  unfold bracket
  rw [hd.fderiv,two_smul]
  change ‖(1 / (2 * bracket ξ)) • (L + L)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity),one_div,inv_mul_le_iff₀ (by positivity)]
  exact (norm_add_le L L).trans ((add_le_add ha ha).trans_eq (by ring))

theorem symbolWeight_gradient (d : ℕ) (hr : 0 ≤ r) :
    Gradient (symbolWeight (d := d) r) (symbolWeight r) := by
  have hd (ξ : Point d) := ((bracket_differentiable d ξ).hasFDerivAt).rpow_const
    (p := r) (.inl (bracket_pos _).ne')
  refine ⟨fun ξ => (hd ξ).differentiableAt,r*‖(coord d).symm.toContinuousLinearMap‖,
    by positivity,?_⟩
  intro ξ
  have hb := bracket_pos ξ
  unfold symbolWeight
  rw [(hd ξ).fderiv,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he := Real.rpow_le_rpow_of_exponent_le (bracket_one ξ) (sub_le_self r zero_le_one)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he hr) (bracket_bound ξ) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

end BerryTabor.Toroidal.FourierLocal
