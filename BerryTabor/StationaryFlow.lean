module

public import BerryTabor.StationaryEvolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-! # Evolution of the normalized integral, including the endpoint h = 0 -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


variable (q : Fin m → ℝ) (a : Amp m)

def integrand (h : ℝ) (w : E m) := (𝓕⁻ a) w * cexp (h * multiplier q w)

theorem integrand_norm (h : ℝ) (w : E m) :
    ‖integrand q a h w‖ = ‖(𝓕⁻ a) w‖ := by
  simp [integrand,Complex.norm_exp,multiplier,Complex.mul_re]

theorem integrand_measurable (h : ℝ) : AEStronglyMeasurable (integrand q a h) volume := by
  have hc : Continuous (fun w => (𝓕⁻ a) w) := (𝓕⁻ a).continuous
  apply Continuous.aestronglyMeasurable
  unfold integrand multiplier form
  fun_prop

theorem integrand_int (h : ℝ) : Integrable (integrand q a h) :=
  (𝓕⁻ a).integrable.mono (integrand_measurable q a h)
    (.of_forall fun w => (integrand_norm q a h w).le)

theorem integrand_deriv (h : ℝ) (w : E m) :
    HasDerivAt (fun t => integrand q a t w) (integrand q (lap q a) h w) h := by
  have hd : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 h := Complex.ofRealCLM.hasDerivAt
  have ht := ((hd.mul_const (multiplier q w)).cexp).const_mul ((𝓕⁻ a) w)
  convert! ht using 1
  all_goals simp only [integrand,inv_lap]
  all_goals ring

theorem flow_deriv (h : ℝ) :
    HasDerivAt (evolve q a) (evolve q (lap q a) h) h := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand q a) (F' := integrand q (lap q a))
    (bound := fun w => ‖(𝓕⁻ (lap q a)) w‖)
    univ_mem (.of_forall (integrand_measurable q a)) (integrand_int q a h)
    (integrand_measurable q (lap q a) h)
    (.of_forall fun w t _ => (integrand_norm q (lap q a) t w).le)
    (𝓕⁻ (lap q a)).integrable.norm
    (.of_forall fun w t _ => integrand_deriv q a t w)).2

theorem flow_zero : evolve q a 0 = a 0 := by
  have he : (𝓕 (𝓕⁻ a)) (0 : E m) = a 0 := by rw [FourierTransform.fourier_fourierInv_eq]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at he
  simpa [evolve] using he

def mass (a : Amp m) := ∫ w, ‖(𝓕⁻ a) w‖

theorem flow_bound (h : ℝ) : ‖evolve q a h‖ ≤ mass a := by
  refine (norm_integral_le_integral_norm (integrand q a h)).trans ?_
  simp only [integrand_norm,mass,le_refl]

end BerryTabor.Stationary
