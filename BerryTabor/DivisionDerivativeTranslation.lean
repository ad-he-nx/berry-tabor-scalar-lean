module

public import BerryTabor.UnityGrowth
public import BerryTabor.DivisionWindowBound

@[expose] public section


/-! # Translation costs in the convolution estimates -/
noncomputable section
namespace BerryTabor.Canonical.Division.Sample
open Stationary MeasureTheory Set Topology Filter Function
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box renaming Point → VecP
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n k : ℕ} {r h : ℝ} {a : ℝ → E d × E d → ℂ}

theorem coord_scaled (t : E d) (hh : ‖h‖ ≤ 1) :
    ‖h • coord d t‖ ≤ ‖coord d t‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hh

theorem coord_shift (t : E d) :
    1 + (1 + ‖coord d t‖) ≤ (1+directCost d) * (1+‖t‖) := by
  have he := (coord d).toContinuousLinearMap.le_opNorm t
  change ‖coord d t‖ ≤ _ at he
  unfold directCost
  nlinarith [norm_nonneg t,norm_nonneg (coord d).toContinuousLinearMap]

theorem translated (d : ℕ) (r : ℝ) :
    ∃ (k : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ (t : E d) (ξ z : VecP d),
      ‖z-ξ‖ ≤ 1 + ‖coord d t‖ →
      symbolWeight r z ≤ D * symbolWeight r ξ * (1 + ‖t‖)^k := by
  obtain ⟨k,C,hc,he⟩ := symbolWeight_growth d r
  have hd := directCost_pos d
  refine ⟨k,C * (1+directCost d)^k,by positivity,?_⟩
  intro t ξ z hz
  have hh := he ξ (z-ξ)
  rw [add_sub_cancel] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((add_le_add (le_refl 1) hz).trans (coord_shift t)) k)
      (mul_nonneg hc.le (symbolWeight_pos r ξ).le)).trans_eq ?_)
  rw [mul_pow]
  ring


theorem shifted_near {ξ η : VecP d} {t : E d} (he : ‖η-ξ‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    ‖η + h • coord d t - ξ‖ ≤ 1 + ‖coord d t‖ := by
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add he (coord_scaled t hh))

theorem pointwise {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : VecP d → F} {C D : ℝ} (hc : 0 ≤ C)
    (hu : Differentiable ℝ u) (hb : ∀ z, ‖fderiv ℝ u z‖ ≤ C * symbolWeight r z)
    (hs : ∀ (t : E d) (ξ z : VecP d), ‖z-ξ‖ ≤ 1 + ‖coord d t‖ →
      symbolWeight r z ≤ D * symbolWeight r ξ * (1 + ‖t‖)^k)
    {t : E d} {ξ x y : VecP d}
    (hx : ‖x-ξ‖ ≤ 1 + ‖coord d t‖) (hy : ‖y-ξ‖ ≤ 1 + ‖coord d t‖) :
    ‖u y-u x‖ ≤ C * (D * symbolWeight r ξ * (1 + ‖t‖)^k) * ‖y-x‖ := by
  simp only [← dist_eq_norm,← Metric.mem_closedBall] at hx hy
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hu z)
    (fun z hz => (hb z).trans (mul_le_mul_of_nonneg_left
      (hs _ _ _ (by rwa [← dist_eq_norm,← Metric.mem_closedBall])) hc)) hx hy


theorem weight_mono (r : ℝ) (ξ : VecP d) :
    symbolWeight (r-1) ξ ≤ symbolWeight r ξ := by
  exact Real.rpow_le_rpow_of_exponent_le (bracket_one ξ) (sub_le_self r zero_le_one)

theorem powers {x : ℝ} (hx : 0 ≤ x) {k l : ℕ} (hl : k ≤ l) :
    (1+x)^k ≤ (1+x)^l :=
  pow_le_pow_right₀ (by simpa using hx) hl

end BerryTabor.Canonical.Division.Sample
