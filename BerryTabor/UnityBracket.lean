module

public import BerryTabor.TransportCalculus

@[expose] public section


/-!
# Elliptic weights in ordinary momentum coordinates

The smooth Japanese bracket uses the Euclidean norm. The torus
Fourier estimates use the sup norm on a tuple of coordinates.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}


def bracket (ξ : Point d) := Real.sqrt (1 + ‖(coord d).symm ξ‖ ^ 2)
def symbolWeight (r : ℝ) (ξ : Point d) := bracket ξ ^ r
def directCost (d : ℕ) := 1 + ‖(coord d).toContinuousLinearMap‖
def inverseCost (d : ℕ) := 1 + ‖(coord d).symm.toContinuousLinearMap‖

theorem directCost_pos (d : ℕ) : 0 < directCost d := by unfold directCost; positivity
theorem inverseCost_pos (d : ℕ) : 0 < inverseCost d := by unfold inverseCost; positivity

theorem bracket_one (ξ : Point d) : 1 ≤ bracket ξ :=
  Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem bracket_pos (ξ : Point d) : 0 < bracket ξ := zero_lt_one.trans_le (bracket_one ξ)

theorem euclidean_le (ξ : Point d) : ‖(coord d).symm ξ‖ ≤ bracket ξ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem sup_le_bracket (ξ : Point d) : 1 + ‖ξ‖ ≤ directCost d * bracket ξ := by
  have he := (coord d).toContinuousLinearMap.le_opNorm ((coord d).symm ξ)
  change ‖coord d ((coord d).symm ξ)‖ ≤ _ at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  rw [directCost,add_mul,one_mul]
  exact add_le_add (bracket_one _) (he.trans
    (mul_le_mul_of_nonneg_left (euclidean_le _) (norm_nonneg _)))

theorem bracket_le_sup (ξ : Point d) : bracket ξ ≤ inverseCost d * (1 + ‖ξ‖) := by
  have he := (coord d).symm.toContinuousLinearMap.le_opNorm ξ
  change ‖(coord d).symm ξ‖ ≤ _ at he
  refine le_trans (b := 1 + ‖(coord d).symm ξ‖) ?_ ?_
  · apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [norm_nonneg ((coord d).symm ξ)]
  · unfold inverseCost
    nlinarith [norm_nonneg ξ,norm_nonneg (coord d).symm.toContinuousLinearMap]

theorem symbolWeight_pos (r : ℝ) (ξ : Point d) : 0 < symbolWeight r ξ :=
  Real.rpow_pos_of_pos (bracket_pos _) _

theorem reduced_weight (r : ℝ) (ξ : Point d) :
    symbolWeight (r-1) ξ ≤ directCost d * level (symbolWeight r) 1 ξ := by
  have hp := symbolWeight_pos r ξ
  rw [symbolWeight,Real.rpow_sub (bracket_pos _),Real.rpow_one]
  change symbolWeight r ξ / bracket ξ ≤ _
  simp only [level,decay,damp,one_mul,pow_one,← div_eq_mul_inv]
  rw [← mul_div_assoc,div_le_div_iff₀ (bracket_pos _) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (sup_le_bracket ξ) hp.le).trans_eq (by ring)

end BerryTabor.Toroidal.FourierLocal
