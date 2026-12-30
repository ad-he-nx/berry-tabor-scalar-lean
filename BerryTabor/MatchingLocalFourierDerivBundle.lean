module

public import BerryTabor.StationaryFourierSlope
public import BerryTabor.StationaryDifference

@[expose] public section


/-! # Smoothness of Fourier evaluation in the stationary parameters -/

noncomputable section
namespace BerryTabor.Stationary.Family
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι : Type} [Fintype ι]

def fourierEval (w : E m) : Amp m →ₗ[ℝ] ℂ where
  toFun a := 𝓕 a w
  map_add' a b := by rw [FourierTransform.fourier_add,add_apply]
  map_smul' t a := by rw [FourierTransform.fourier_smul,smul_apply]; rfl

omit [FiniteDimensional ℝ P] in
theorem fourier_continuous (A : Family P m) (w : E m) :
    Continuous (fun p => 𝓕 (A.bundle p) w) := by
  have hu : Continuous (fun a : Amp m => 𝓕 a) := FourierTransform.continuous_fourier
  have hv := (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (E m) ℂ).continuous
  exact (hv.comp (hu.comp A.continuous)).eval_const w

theorem fourier_fderiv (A : Family P m) (w : E m) (b : Module.Basis ι ℝ P) (p : P) :
    HasFDerivAt (fun y => 𝓕 (A.bundle y) w)
      (∑ i, (coordinate b i).smulRight (𝓕 ((A.variation (b i)).bundle p) w)) p := by
  let L (y : P) := ∑ i, (coordinate b i).smulRight (𝓕 ((A.diff p (b i)).bundle y) w)
  have hc : Continuous L := continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ P ℂ (coordinate b i)).continuous.comp
      ((A.diff p (b i)).fourier_continuous w)
  have he : L p = ∑ i, (coordinate b i).smulRight
      (𝓕 ((A.variation (b i)).bundle p) w) := by simp only [L,A.self]
  rw [← he]
  apply slope hc
  intro r
  change fourierEval w (A.bundle r) - fourierEval w (A.bundle p) = _
  rw [← map_sub,A.difference b]
  simp only [map_sum,map_smul,L,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

theorem fourier_smooth (A : Family P m) (w : E m) :
    ContDiff ℝ ∞ (fun p => 𝓕 (A.bundle p) w) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing A with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact A.fourier_continuous w
  | succ k ih =>
    let b := Module.finBasis ℝ P
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (A.fourier_fderiv w b p).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun p => 𝓕 (A.bundle p) w) = _ from
      funext (fun p => (A.fourier_fderiv w b p).fderiv)]
    exact ContDiff.sum (fun i _ => contDiff_const.smulRight (ih (A.variation (b i))))

theorem fourier_partial (A : Family P m) (w : E m) (p d : P) :
    fderiv ℝ (fun y => 𝓕 (A.bundle y) w) p d = 𝓕 ((A.variation d).bundle p) w := by
  have hf := ((A.fourier_smooth w).differentiable (by simp) p).hasFDerivAt
  apply (hf.hasLineDerivAt d).unique
  have h := A.fourier_deriv w p d 0
  rw [zero_smul,add_zero] at h
  exact h

end BerryTabor.Stationary.Family
