module

public import BerryTabor.MorseRadial

@[expose] public section


/-! # The value of the second divided difference at the origin -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


open MeasureTheory
variable [FiniteDimensional ℝ V]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : V → F}

omit [FiniteDimensional ℝ V] [CompleteSpace F] in
theorem radial_dx_zero (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    dx (radial f) (0,t) = t • fderiv ℝ (fderiv ℝ f) 0 := by
  let e (z : V × ℝ) := z.2 • z.1
  have he : Differentiable ℝ e := differentiable_snd.smul differentiable_fst
  have hf' := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hi : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ V ℝ) (0,t) := hasFDerivAt_fst
  have hj : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ V ℝ) (0,t) := hasFDerivAt_snd
  have he' := hj.smul hi
  have hz : e (0,t) = 0 := smul_zero _
  rw [dx,show radial f = fderiv ℝ f ∘ e from rfl, fderiv_comp _ (hf' _) (he _),hz,show fderiv ℝ e (0,t) = _ from he'.fderiv]
  ext v w
  simp [ContinuousLinearMap.comp_apply,smul_apply]

theorem step_deriv (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (step f) 0 = (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) 0 := by
  rw [step,(average_deriv (smooth_radial hf) 0).fderiv,average]
  simp only [radial_dx_zero hf]
  rw [integral_smul_const,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,integral_id]
  norm_num

end BerryTabor.Morse
