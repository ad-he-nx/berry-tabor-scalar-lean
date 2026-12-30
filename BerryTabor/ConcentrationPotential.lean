module

public import BerryTabor.ConcentrationClassicalElliptic
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section


/-!
# Multiplication by a real smooth potential on Haar L²

This example uses the maximal-domain Fourier multiplier of H plus
ordinary pointwise multiplication by hV. There is no quantization
hypothesis in the final specialization.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Potential

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff ENNReal ComplexConjugate Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


open Matching (TorusSpace)

variable {d n : ℕ}

def toComplex (V : C(Angle d, ℝ)) : C(Angle d, ℂ) :=
  ⟨fun t => V t,Complex.continuous_ofReal.comp V.continuous⟩

/-- Pointwise multiplication by a bounded real potential on Haar L². -/
def mul (V : C(Angle d, ℝ)) : TorusSpace (Fin d) →L[ℂ] TorusSpace (Fin d) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    (ContinuousMap.toLp ∞ volume ℂ (toComplex V))

theorem mul_apply (V : C(Angle d, ℝ)) (x : TorusSpace (Fin d)) :
    ⇑(mul V x) =ᵐ[volume] fun t => (V t : ℂ) * x t := by
  rw [mul,ContinuousLinearMap.holderL_apply_apply]
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
    (ContinuousMap.toLp ∞ volume ℂ (toComplex V)) x).trans ?_
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ∞) volume (toComplex V)] with t ht
  rw [ht]
  rfl

theorem mul_sa (V : C(Angle d, ℝ)) : IsSelfAdjoint (mul V) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (mul V x) y = inner ℂ x (mul V y)
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mul_apply V x,mul_apply V y] with t hx hy
  rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem mul_entry (V : C(Angle d, ℝ)) (z w : Label d) :
    inner ℂ (mFourierLp 2 (z+w)) (mul V (mFourierLp 2 z)) =
      mFourierCoeff (fun t => (V t : ℂ)) w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mul_apply V (mFourierLp 2 z),coeFn_mFourierLp 2 (z+w),
    coeFn_mFourierLp 2 z] with t he ht hu
  rw [he,ht,hu,RCLike.inner_apply,← mFourier_neg,smul_eq_mul,mul_assoc,← mFourier_add]
  rw [neg_add,← add_assoc,add_neg_cancel,zero_add,mul_comm]

/-- The diagonal multiplier plus the ordinary real potential hV. -/
def operator (V : C(Angle d, ℝ)) (H : Point d → ℝ) (θ : Offset d) (h : ℝ) : Wave d :=
  perturbed mFourierBasis (fun z => H (location θ h ((),integerAction d z))) (mul (h • V))

theorem operator_sa (V : C(Angle d, ℝ)) (H : Point d → ℝ) (θ : Offset d) (h : ℝ) :
    IsSelfAdjoint (operator V H θ h) := perturbed_selfAdjoint _ _ (mul_sa _)

def amplitude (V : C(Angle d, ℝ)) : Prescription.AngularFamily d :=
  fun h _ t => h * V t

theorem weyl (V : C(Angle d, ℝ)) (H : Batch.FunctionSpace d) (θ : Offset d) (h : ℝ) :
    Prescription.Weyl H (amplitude V) θ h (operator V H.val θ h) := by
  refine ⟨operator_sa _ _ _ _,?_⟩
  intro z
  have he (y : Label d) : mFourierBasis y = mFourierLp 2 y := by simp
  unfold operator
  rw [← he z]
  refine ⟨Matching.multiplier_dom _ _ z,fun w => ?_⟩
  rw [perturbed_basis,inner_add_right,inner_smul_right,← he (z+w),
    orthonormal_iff_ite.mp mFourierBasis.orthonormal,he (z+w),he z,mul_entry]
  simp only [add_eq_left,mul_ite,mul_one,mul_zero]
  rfl

end BerryTabor.Toroidal.Angular.Potential
