module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section


/-!
# Physical kernel errors

A continuous remainder kernel on two compact configuration spaces
defines a linear map on L². Its norm is controlled by one supremum bound.
No bounds on derivatives, frequencies or matrix elements are needed.
-/
noncomputable section
namespace BerryTabor.SmoothRemainder
open MeasureTheory
open scoped ComplexConjugate

variable {M T : Type} [TopologicalSpace M] [TopologicalSpace T] [CompactSpace M]
    [CompactSpace T] [MeasurableSpace M] [MeasurableSpace T]
    [BorelSpace M] [BorelSpace T] (m : Measure M) (ν : Measure T)
    [IsFiniteMeasure m] [IsFiniteMeasure ν] (K : C(M × T, ℂ))

def embed {U : Type} [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U]
    [BorelSpace U] (μ : Measure U) [IsFiniteMeasure μ] : C(U, ℂ) →L[ℂ] Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ

def continuousPart : Lp ℂ 2 ν →ₗ[ℂ] C(M, ℂ) where
  toFun u := ⟨fun x => inner ℂ (embed ν (K.curry x)) u,
    ((embed ν).continuous.comp K.curry.continuous).inner continuous_const⟩
  map_add' u v := by
    ext x
    change inner ℂ (embed ν (K.curry x)) (u + v) = inner ℂ (embed ν (K.curry x)) u + inner ℂ (embed ν (K.curry x)) v
    rw [inner_add_right]
  map_smul' c u := by
    ext x
    change inner ℂ (embed ν (K.curry x)) (c • u) = c * inner ℂ (embed ν (K.curry x)) u
    rw [inner_smul_right]

omit [MeasurableSpace M] [BorelSpace M] in
theorem estimate (u : Lp ℂ 2 ν) :
    ‖continuousPart ν K u‖ ≤ (‖embed ν‖ * ‖K‖) * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have he : ‖K.curry x‖ ≤ ‖K‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => K.norm_coe_le_norm (x,t)
  exact (norm_inner_le_norm (embed ν (K.curry x)) u).trans
    (mul_le_mul_of_nonneg_right ((embed ν).le_of_opNorm_le_of_le le_rfl he) (norm_nonneg _))

def op : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 m :=
  (embed m).comp ((continuousPart ν K).mkContinuous _ (estimate ν K))

theorem bound : ‖op m ν K‖ ≤ (‖embed m‖ * ‖embed ν‖) * ‖K‖ := by
  rw [mul_assoc]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖embed m (continuousPart ν K u)‖ ≤ _
  rw [mul_assoc]
  exact (embed m).le_of_opNorm_le_of_le le_rfl (estimate ν K u)

theorem formula (u : Lp ℂ 2 ν) :
    ∀ᵐ x ∂m, op m ν K u x = ∫ t, conj (K (x,t)) * u t ∂ν := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m (continuousPart ν K u)] with x hx
  change (embed m (continuousPart ν K u)) x = _
  rw [embed,hx]
  change inner ℂ (embed ν (K.curry x)) u = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (K.curry x)] with t ht
  rw [embed,ht,RCLike.inner_apply']
  rfl

end BerryTabor.SmoothRemainder
