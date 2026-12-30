module

public import BerryTabor.MorseIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! # Smooth first and second divided differences along rays -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


open MeasureTheory

variable [FiniteDimensional ℝ V]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def radial (f : V → F) (z : V × ℝ) := fderiv ℝ f (z.2 • z.1)

def step (f : V → F) := average (radial f)

variable {f : V → F}

omit [FiniteDimensional ℝ V] [CompleteSpace F] in
theorem smooth_radial (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radial f) :=
  (hf.fderiv_right (m := ∞) (by simp)).comp (contDiff_snd.smul contDiff_fst)

theorem smooth_step (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (step f) :=
  smooth_average (smooth_radial hf)

omit [FiniteDimensional ℝ V] in
theorem step_apply (hf : ContDiff ℝ ∞ f) (x : V) : step f x x = f x - f 0 := by
  have hc : Continuous (fun t => radial f (x,t)) :=
    (smooth_radial hf).continuous.comp (continuous_const.prodMk continuous_id)
  have he (t : ℝ) : HasDerivAt (fun s : ℝ => f (s • x)) (radial f (x,t) x) t := by
    have hu : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    exact ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hu
  have hi : IntegrableOn (fun t => radial f (x,t)) (Icc 0 1) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [step,average,ContinuousLinearMap.integral_apply hi,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simpa only [one_smul,zero_smul] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => f (t • x)) (a := 0) (b := 1) (fun t _ => he t)
    ((hc.clm_apply continuous_const).intervalIntegrable _ _)

omit [FiniteDimensional ℝ V] in
theorem step_zero (f : V → F) : step f 0 = fderiv ℝ f 0 := by
  simp [step,average,radial,Measure.real]

end BerryTabor.Morse
