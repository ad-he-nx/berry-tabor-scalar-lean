module

public import BerryTabor.UnityGrowth

@[expose] public section


/-! # Momentum derivatives from bounds on first differences -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}


theorem symbolWeight_local (d : ℕ) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ η : Point d, ‖η-ξ‖ ≤ 1 →
      symbolWeight r η ≤ B * symbolWeight r ξ := by
  obtain ⟨k,C,hC,hc⟩ := symbolWeight_growth d r
  refine ⟨C*2^k,by positivity,fun ξ η hh => ?_⟩
  have ht := hc ξ (η-ξ)
  rw [add_sub_cancel] at ht
  have hs : 1+‖η-ξ‖ ≤ 2 := by linarith
  rw [mul_right_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _)
    (mul_nonneg hC.le (symbolWeight_pos r ξ).le))

theorem symbolWeight_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ ξ η : Point d, ‖η-ξ‖ ≤ 1 → symbolWeight r η ≤ B * symbolWeight r ξ)
    (g : Point d → F) (hg : ∀ ξ η, ‖η-ξ‖ ≤ 1 →
      ‖g η - g ξ‖ ≤ C * symbolWeight r ξ * ‖η-ξ‖) (ξ : Point d) :
    ‖fderiv ℝ g ξ‖ ≤ C * B * symbolWeight r ξ := by
  have hp := symbolWeight_pos r ξ
  let L : NNReal := ⟨C * B * symbolWeight r ξ,by positivity⟩
  apply norm_fderiv_le_of_lipschitzOn ℝ (C := L)
    (Metric.ball_mem_nhds ξ (by norm_num : (0:ℝ) < 1/2))
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hx : dist u ξ < 1/2 := Metric.mem_ball.mp hu
  have hy : dist v ξ < 1/2 := Metric.mem_ball.mp hv
  have hs : ‖u-v‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right u v ξ]
  have hw : ‖v-ξ‖ ≤ 1 := by rw [← dist_eq_norm]; linarith
  rw [dist_eq_norm,dist_eq_norm]
  exact (hg v u hs).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hb ξ v hw) hC).trans_eq (mul_assoc _ _ _).symm)
    (norm_nonneg _))

end BerryTabor.Toroidal.FourierLocal
