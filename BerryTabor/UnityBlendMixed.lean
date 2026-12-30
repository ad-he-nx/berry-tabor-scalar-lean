module

public import BerryTabor.UnityLocalGrowth
public import BerryTabor.UnityBlendFamily

@[expose] public section


/-! # Mixed estimates for the periodic complete symbol -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

open Stationary
variable {q : ℝ → E d → E d → ℂ} {O V : Set (E d)} {o : Point d}

namespace EuclideanEstimates

namespace Frame

variable (W : Frame V O o)


variable (ha : EuclideanBounds q r)

include ha

theorem variation (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
      ∀ y ξ η, ‖η-ξ‖ ≤ 1 →
        ‖iteratedFDeriv ℝ n (W.lift (inCoordinates q h η)) y -
          iteratedFDeriv ℝ n (W.lift (inCoordinates q h ξ)) y‖ ≤
          C * symbolWeight (r-1) ξ * ‖η-ξ‖ := by
  let Z := {p : Point d × Point d // ‖p.2-p.1‖ ≤ 1}
  let u := fun h (p : Z) => inCoordinates q h p.val.2 - inCoordinates q h p.val.1
  let w := fun (_ : ℝ) (p : Z) => symbolWeight (r-1) p.val.1 * ‖p.val.2-p.val.1‖
  have hw : ∀ᶠ h : ℝ in 𝓝[≥] 0, ∀ p : Z, 0 ≤ w h p :=
    .of_forall fun _ _ => mul_nonneg (symbolWeight_pos _ _).le (norm_nonneg _)
  have hs : ∀ᶠ h : ℝ in 𝓝[≥] 0, ∀ p : Z, ContDiff ℝ ∞ (u h p) :=
    (smooth_slices ha).mono fun _ hh _ => (hh _).sub (hh _)
  have he (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
      ∀ p y, ‖iteratedFDeriv ℝ j (u h p) y‖ ≤ C * w h p := by
    obtain ⟨C,hC,hc⟩ := ha.variation j
    exact ⟨C,hC,hc.mono fun _ hh p _ => (hh _ _ p.property _).trans_eq (mul_assoc _ _ _)⟩
  obtain ⟨C,hC,hc⟩ := W.family u w hw hs he n
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,W.smooth_periodic ha] with h hh hh' y ξ η hx
  rw [← iteratedFDeriv_sub_apply (((hh' η).of_le (by simp)).contDiffAt)
    (((hh' ξ).of_le (by simp)).contDiffAt),W.sub,mul_assoc]
  exact hh ⟨(ξ,η),hx⟩ y

theorem mixed (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0, ∀ y,
      let g := fun ξ => iteratedFDeriv ℝ n (W.lift (inCoordinates q h ξ)) y
      Differentiable ℝ g ∧ ∀ ξ, ‖fderiv ℝ g ξ‖ ≤ C * symbolWeight (r-1) ξ := by
  obtain ⟨B,hB,hb⟩ := symbolWeight_local d (r-1)
  obtain ⟨C,hC,hc⟩ := W.variation ha n
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  filter_upwards [ha.smooth,hc] with h hs hh y
  exact ⟨W.lift_partial hs n y,symbolWeight_fderiv hB hC hb _ (hh y)⟩

end Frame
end EuclideanEstimates
end BerryTabor.Toroidal.FourierLocal
