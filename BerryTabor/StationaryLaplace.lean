module

public import BerryTabor.StationaryGaussian

@[expose] public section


/-! # The constant coefficient operator for diagonal stationary phase -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


open LineDeriv

def form (q : Fin m → ℝ) (x : E m) : ℝ := ∑ i, q i * x i ^ 2

def multiplier (q : Fin m → ℝ) (x : E m) : ℂ :=
  -π * I * form (fun i => (q i)⁻¹) x

def axis (i : Fin m) : E m := EuclideanSpace.single i 1

def lap (q : Fin m → ℝ) : Amp m →L[ℂ] Amp m :=
  ∑ i, (I / (4 * π * q i)) • (lineDerivOpCLM ℂ (Amp m) (axis i)).comp
    (lineDerivOpCLM ℂ (Amp m) (axis i))

theorem inv_partial (i : Fin m) (a : Amp m) (w : E m) :
    (𝓕⁻ (∂_{axis i} a)) w = -(2 * π * I) * w i * (𝓕⁻ a) w := by
  have ht : (inner ℝ · (axis i)).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  rw [smul_apply,SchwartzMap.smulLeftCLM_apply_apply ht]
  simp [axis, EuclideanSpace.inner_single_right,Complex.real_smul, mul_assoc]

theorem inv_lap (q : Fin m → ℝ) (a : Amp m) (w : E m) :
    (𝓕⁻ (lap q a)) w = multiplier q w * (𝓕⁻ a) w := by
  simp only [lap,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,FourierTransform.fourierInv_sum,FourierTransform.fourierInv_smul,
    smul_eq_mul,multiplier,form,ofReal_sum,
    ofReal_mul,ofReal_inv,ofReal_pow,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change I / (4 * π * q i) * (𝓕⁻ (∂_{axis i} (∂_{axis i} a))) w = _
  rw [inv_partial,inv_partial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp [I_sq]

end BerryTabor.Stationary
