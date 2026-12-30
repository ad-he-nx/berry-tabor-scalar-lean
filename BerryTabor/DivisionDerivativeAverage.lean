module

public import BerryTabor.DivisionTemperateMaps

@[expose] public section


/-! # Bounds for spatial derivatives of Schwartz averages -/
noncomputable section
namespace BerryTabor.Canonical.Division.Temp
open Stationary MeasureTheory Set Topology Filter Function
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V F : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : V × E d → F}


theorem sliced (hu : HasTemperateGrowth u) (t : E d) :
    fderiv ℝ (fun x => u (x,t)) = fun x => dx u (x,t) := by
  ext1 x
  have hi : HasFDerivAt (fun z : V => (z,t)) (ContinuousLinearMap.inl ℝ V (E d)) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact ((hu.1.differentiable (by simp) _).hasFDerivAt.comp x hi).fderiv

theorem avg_estimate [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [FiniteDimensional ℝ V] (f : Amp d) (hu : HasTemperateGrowth u) (x : V)
    {B : E d → ℝ} (hb : Integrable fun t => ‖f t‖ * B t)
    (hx : ∀ t, ‖iteratedFDeriv ℝ n (fun y => u (y,t)) x‖ ≤ B t) :
    ‖iteratedFDeriv ℝ n (avg f u) x‖ ≤ ∫ t, ‖f t‖ * B t := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hx ⊢
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (integrable f hu x).norm hb (fun t => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hx t) (norm_nonneg _)))
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (avg f u) = avg f (dx u)
      from funext fun y => (derivative f hu y).fderiv]
    apply ih (growth_dx hu)
    intro t
    rw [← sliced hu,norm_iteratedFDeriv_fderiv]
    exact hx t

end BerryTabor.Canonical.Division.Temp
