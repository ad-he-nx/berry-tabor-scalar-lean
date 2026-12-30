module

public import BerryTabor.RareRapidScalar
public import BerryTabor.ConcentrationFamily
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section


/-!
# Nonstationary phase without straightening the phase

The frequency is h⁻¹ and the real phase can be nonlinear. The exact
one-step identity below uses ordinary integration by parts on a finite
dimensional vector space. Derivatives fall only on smooth compactly
supported amplitudes.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Nonstationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wave (φ : E → ℝ) (h : ℝ) (x : E) : ℂ := Complex.exp ((Complex.I / h) * φ x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem wave_norm (φ : E → ℝ) (h : ℝ) (x : E) : ‖wave φ h x‖ = 1 := by
  rw [wave,show (Complex.I / h) * φ x = ((φ x / h : ℝ):ℂ) * Complex.I by
    rw [Complex.ofReal_div]; ring,Complex.norm_exp_ofReal_mul_I]

variable {φ : E → ℝ} {a : E → ℂ} {h : ℝ}

theorem wave_smooth (hφ : ContDiff ℝ ∞ φ) (h : ℝ) :
    ContDiff ℝ ∞ (wave φ h) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp

theorem wave_derivative (hφ : ContDiff ℝ ∞ φ) (h : ℝ) (x v : E) :
    fderiv ℝ (wave φ h) x v =
      (Complex.I / h) * (fderiv ℝ φ x v : ℂ) * wave φ h x := by
  have he := (Complex.ofRealCLM.hasFDerivAt.comp x
    ((hφ.differentiable (by simp)) x).hasFDerivAt).const_mul (Complex.I / h)
  rw [show fderiv ℝ (wave φ h) x = _ from he.cexp.fderiv]
  change wave φ h x * ((Complex.I / h) * (fderiv ℝ φ x v : ℂ)) = _
  rw [mul_comm]

def directional (a : E → ℂ) (v : E) (x : E) := fderiv ℝ a x v

theorem directional_smooth (ha : ContDiff ℝ ∞ a) (v : E) :
    ContDiff ℝ ∞ (directional a v) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem directional_compact (ha : HasCompactSupport a) (v : E) :
    HasCompactSupport (directional a v) :=
  (ha.fderiv ℝ).comp_left (g := fun D : E →L[ℝ] ℂ => D v) rfl

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

def osc (μ : Measure E) (φ : E → ℝ) (a : E → ℂ) (h : ℝ) :=
  ∫ x, a x * wave φ h x ∂μ

omit [FiniteDimensional ℝ E] in
theorem integrable (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (h : ℝ) :
    Integrable (fun x => a x * wave φ h x) μ :=
  (ha.continuous.mul (wave_smooth hφ h).continuous).integrable_of_hasCompactSupport hc.mul_right

theorem one_step (μ : Measure E) [μ.IsAddHaarMeasure] (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hh : 0 < h) (v : E) :
    osc μ φ (fun x => (fderiv ℝ φ x v) • a x) h =
      Complex.I * h * osc μ φ (directional a v) h := by
  have hw := wave_smooth hφ h
  have hd : Integrable (fun x => a x * fderiv ℝ (wave φ h) x v) μ :=
    (ha.continuous.mul (directional_smooth hw v).continuous).integrable_of_hasCompactSupport hc.mul_right
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := a) (g := wave φ h) (v := v)
    (integrable hφ (directional_smooth ha v) (directional_compact hc v) h)
    hd (integrable hφ ha hc h) (fun x _ => ha.differentiable (by simp) x)
    (fun x _ => hw.differentiable (by simp) x)
  change _ = Complex.I * h * (∫ x, fderiv ℝ a x v * wave φ h x ∂μ)
  rw [← neg_neg (∫ x, fderiv ℝ a x v * wave φ h x ∂μ),← he,← integral_neg,← integral_const_mul]
  unfold osc
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_derivative hφ,Complex.real_smul]
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

end BerryTabor.Nonstationary
