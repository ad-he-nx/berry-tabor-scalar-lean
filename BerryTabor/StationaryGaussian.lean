module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section


/-! # The Fourier transform of a diagonal complex Gaussian

Each coordinate is allowed a different complex width. This keeps both
signs of the oscillatory Hessian, including the phase of the prefactor.
-/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Amp (m : ℕ) := SchwartzMap (E m) ℂ

def gauss (b : Fin m → ℂ) (x : E m) : ℂ := cexp (-∑ i, b i * (x i : ℂ)^2)

def prefactor (b : Fin m → ℂ) : ℂ := ∏ i, (π / b i) ^ (1 / 2 : ℂ)

def dual (b : Fin m → ℂ) (i : Fin m) : ℂ := (π:ℂ)^2 / b i

variable {b : Fin m → ℂ}

theorem integrable_gauss (hb : ∀ i, 0 < (b i).re) : Integrable (gauss b) := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simpa only [Function.comp_def, gauss, PiLp.toLp_apply, zero_mul,
    Finset.sum_const_zero,add_zero] using
    GaussianFourier.integrable_cexp_neg_sum_mul_add hb (fun _ => 0)

theorem fourier_gauss (hb : ∀ i, 0 < (b i).re) (w : E m) :
    𝓕 (gauss b) w = prefactor b * gauss (dual b) w := by
  let c := fun i => (-2 * (π:ℂ) * I) * w i

  rw [fourier_eq',← (PiLp.volume_preserving_toLp (Fin m)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine Eq.trans ?_ ((GaussianFourier.integral_cexp_neg_sum_mul_add hb c).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul,gauss,← Complex.exp_add,ofReal_neg,ofReal_mul,
      PiLp.inner_apply,RCLike.inner_apply,conj_trivial,ofReal_sum,Finset.mul_sum,
      Finset.sum_mul,ofReal_ofNat]
    congr 1
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c]
    ring
  · rw [Finset.prod_mul_distrib,prefactor,gauss,← Complex.exp_sum,← Finset.sum_neg_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c,dual]
    simp only [mul_pow,I_sq]
    ring

theorem transfer (hb : ∀ i, 0 < (b i).re) (a : Amp m) :
    (∫ x, a x * gauss b x) =
      prefactor b * ∫ w, (𝓕⁻ a) w * gauss (dual b) w := by
  have he : (∫ x, (𝓕 (𝓕⁻ a)) x * gauss b x) = ∫ w, (𝓕⁻ a) w * 𝓕 (gauss b) w := by
    simpa only [flip_innerₗ] using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (E m))
      continuous_fourierChar continuous_inner (show Integrable (fun x => (𝓕⁻ a) x) from (𝓕⁻ a).integrable) (integrable_gauss hb)
  simpa only [FourierTransform.fourier_fourierInv_eq, fourier_gauss hb, mul_left_comm _ (prefactor b),
    integral_const_mul] using he

end BerryTabor.Stationary
