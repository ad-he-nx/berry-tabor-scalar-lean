module

public import BerryTabor.PlaneAction

@[expose] public section


/-! # A Hilbert space error estimate by Plancherel and Cauchy–Schwarz -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {r : E d → Y}

theorem integrable_error (hr : MemLp r 2 volume) (v : PhysicalSpace d) :
    Integrable (fun s => v s • r s) := by
  refine ((Lp.memLp v).norm.integrable_mul hr.norm).mono'
    ((Lp.memLp v).aestronglyMeasurable.smul hr.aestronglyMeasurable) (.of_forall fun s => ?_)
  rw [norm_smul]
  exact le_rfl

theorem error_estimate (hr : MemLp r 2 volume) (v : PhysicalSpace d) :
    ‖∫ s, v s • r s‖ ≤ ‖hr.toLp r‖ * ‖v‖ := by
  have hv := (Lp.memLp v).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : (∫ s, ‖v s • r s‖) = inner ℝ (hr.norm.toLp _) (hv.toLp _) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr.norm.coeFn_toLp,hv.coeFn_toLp] with s hs ht
    rw [hs,ht,norm_smul,Real.inner_apply,mul_comm]
  rw [hi]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  simp only [Lp.norm_toLp,eLpNorm_norm _ hr.aestronglyMeasurable,
    eLpNorm_norm _ (Lp.memLp v).aestronglyMeasurable]
  rw [Lp.norm_def v]

def errorMap (hr : MemLp r 2 volume) : PhysicalSpace d →ₗ[ℂ] Y where
  toFun v := ∫ s, v s • r s
  map_add' v w := by
    rw [← integral_add (integrable_error hr v) (integrable_error hr w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add v w] with s hs
    simp only [hs,Pi.add_apply,add_smul]
  map_smul' c v := by
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c v] with s hs
    simp only [hs,Pi.smul_apply,smul_smul,smul_eq_mul]

def residual (hr : MemLp r 2 volume) : PhysicalSpace d →L[ℂ] Y :=
  ((errorMap hr).mkContinuous ‖hr.toLp r‖ (error_estimate hr)).comp
    (Lp.fourierTransformₗᵢ (E d) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

theorem residual_norm (hr : MemLp r 2 volume) : ‖residual hr‖ ≤ ‖hr.toLp r‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact (error_estimate hr (𝓕 v)).trans_eq (by rw [Lp.norm_fourier_eq])

theorem residual_apply (hr : MemLp r 2 volume) (u : Amp d) :
    residual hr (u.toLp 2) = ∫ s, (𝓕 u) s • r s := by
  change (∫ s, (𝓕 (u.toLp 2 volume) : PhysicalSpace d) s • r s) = _
  rw [SchwartzMap.toLp_fourier_eq]
  apply integral_congr_ae
  filter_upwards [(𝓕 u).coeFn_toLp (p := 2) (by norm_num)] with s hs
  rw [hs]

end BerryTabor.Canonical.Transport.Plane
