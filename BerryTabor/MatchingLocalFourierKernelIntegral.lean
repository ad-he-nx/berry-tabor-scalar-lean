module

public import BerryTabor.MatchingLocalFourierConvolution

@[expose] public section


/-!
# Euclidean oscillatory integral for the local kernel

A compactly supported cutoff in the displacement variable gives a
genuine absolutely convergent oscillatory integral over position and
momentum with the normalized factor h to the negative dimension.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

def kernelIntegral (a : E d → ℂ) (ρ : E d → ℝ) (u : E d → ℂ) (h : ℝ) :=
  (∫ z : E d × E d, a z.2 * (ρ z.1 * u z.1) *
    Bilinear.oscillation h (-⟪z.2,z.1⟫)) / (h:ℂ)^d

theorem kernelIntegral_eq (a : Amp d) (ρ : E d → ℝ) (u : E d → ℂ)
    (hr : Continuous ρ) (hr' : HasCompactSupport ρ) (hu : Continuous u)
    {h : ℝ} (hh : 0 < h) :
    kernelIntegral a ρ u h =
      ∫ y, (𝓕 a) y * ((ρ (h • y):ℂ) * u (h • y)) := by
  let f (z : E d × E d) := a z.2 * (ρ z.1 * u z.1) *
    Bilinear.oscillation h (-⟪z.2,z.1⟫)
  have hc : Continuous f := by
    have := a.continuous
    unfold f Bilinear.oscillation
    fun_prop (disch := exact Complex.ofReal_ne_zero.mpr hh.ne')
  have hf : Integrable f := by
    have h₁ : Integrable (fun y => (ρ y:ℂ) * u y) volume :=
      ((Complex.continuous_ofReal.comp hr).mul hu).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hr' (by
          intro y hy
          by_contra ht
          exact hy (by simp [image_eq_zero_of_notMem_tsupport ht])))
    refine (h₁.mul_prod a.integrable).mono hc.aestronglyMeasurable (.of_forall fun z => ?_)
    have ho : ‖Bilinear.oscillation h (-⟪z.2,z.1⟫)‖ = 1 := by
      simp [Bilinear.oscillation,Complex.norm_exp,Complex.div_re,mul_assoc]
    simp only [f,norm_mul,ho,mul_one]
    rw [mul_comm]
  have he (y : E d) : (∫ ξ, f (h • y,ξ)) = (𝓕 a) y * ((ρ (h • y):ℂ) * u (h • y)) := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq',← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    have ho : Bilinear.oscillation h (-⟪ξ,h • y⟫) =
        Complex.exp (((-2 * Real.pi * ⟪ξ,y⟫:ℝ):ℂ) * Complex.I) := by
      unfold Bilinear.oscillation
      rw [real_inner_smul_right]
      congr 1
      push_cast
      have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
      field_simp
    simp only [f,ho,smul_eq_mul]
    ring
  simp_rw [← he]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
    (f := fun z => ∫ ξ, f (z,ξ)) h (hR := hh.le)]
  rw [finrank_euclideanSpace_fin,← integral_prod _ hf]
  change (∫ z, f z) / (h:ℂ)^d = _
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_mul_inv,mul_comm]
  rfl

end BerryTabor.Toroidal.FourierLocal
