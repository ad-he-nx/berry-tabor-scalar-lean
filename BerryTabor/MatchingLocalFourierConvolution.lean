module

public import BerryTabor.MatchingLocalFourierKernel
public import BerryTabor.BilinearPull

@[expose] public section


/-!
# Exact Euclidean convolution for a localized toroidal symbol

Fourier inversion on the momentum variable converts the toroidal sum
to an integral on Euclidean space against the periodically extended
test vector. Frequencies use the normalized 2π convention.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instConvolutionCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instConvolutionProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace

def torus (x : E d) := project (coord d x)

theorem torus_continuous : Continuous (torus (d := d)) :=
  (project_continuous d).comp (coord d).continuous

def momentum (h : ℝ) (k : Label d) : E d := (coord d).symm (latticePoint h k)

theorem momentum_apply (h : ℝ) (k : Label d) (i : Fin d) :
    momentum h k i = h * (k i:ℝ) := by
  change coord d (momentum h k) i = _
  rw [momentum,ContinuousLinearEquiv.apply_symm_apply]
  simp [latticePoint,Rare.Box.site]

theorem character (k : Label d) (x : E d) :
    mFourier k (torus x) =
      Complex.exp (((2 * Real.pi * ⟪x,momentum 1 k⟫:ℝ):ℂ) * Complex.I) := by
  simp only [mFourier,torus,project,ContinuousMap.coe_mk,AddCircle.fourier_coe_apply]
  rw [PiLp.inner_apply,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.inner_apply,momentum_apply]
  change Complex.exp (2 * _ * _ * _ * ((x i:ℝ):ℂ) / _) = _
  push_cast
  ring_nf

theorem character_translate (k : Label d) (x y : E d) (h : ℝ) :
    mFourier k (torus (x+h • y)) = mFourier k (torus x) *
      Complex.exp (((2 * Real.pi * ⟪y,momentum h k⟫:ℝ):ℂ) * Complex.I) := by
  have he : momentum h k = h • momentum 1 k := by
    ext i
    rw [momentum_apply,PiLp.smul_apply,momentum_apply,one_mul,smul_eq_mul]
  rw [character,character,he,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

def convolution (a : Amp d) (u : C(Angle d,ℂ)) (x : E d) (h : ℝ) :=
  ∫ y, (𝓕 a) y * u (torus (x+h • y))

theorem convolution_sum (a : Amp d) (u : C(Angle d,ℂ))
    (hu : ContDiff ℝ ∞ (u ∘ project)) (x : E d) (h : ℝ) :
    HasSum (fun k : Label d => mFourierCoeff u k *
      (a (momentum h k) * mFourier k (torus x))) (convolution a u x h) := by
  let F (k : Label d) (y : E d) :=
    (𝓕 a) y * (mFourierCoeff u k * mFourier k (torus (x+h • y)))
  have he (k) : ∫ y, F k y = mFourierCoeff u k *
      (a (momentum h k) * mFourier k (torus x)) := by
    have hh : (𝓕⁻ (𝓕 a)) (momentum h k) = a (momentum h k) := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at hh
    rw [← hh,← integral_mul_const,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold F
    rw [character_translate]
    simp only [smul_eq_mul]
    ring
  have hm (k) : Continuous (F k) := (𝓕 a).continuous.mul
    (continuous_const.mul ((mFourier k).continuous.comp
      (torus_continuous.comp (show Continuous (fun y : E d => x+h • y) by fun_prop))))
  have hs : Summable (fun k => ‖mFourierCoeff u k‖) := by
    simpa using weighted_series hu 0
  simp_rw [← he]
  apply hasSum_integral_of_dominated_convergence (fun k y => ‖(𝓕 a) y‖ * ‖mFourierCoeff u k‖)
    (fun k => (hm k).aestronglyMeasurable)
  · intro k
    exact .of_forall fun y => by simp only [F,norm_mul,unit_norm,mul_one,le_refl]
  · exact .of_forall fun y => hs.mul_left _
  · simp_rw [tsum_mul_left]
    exact (𝓕 a).integrable.norm.mul_const _
  · filter_upwards with y
    exact (hasSum_mFourier_series_apply_of_summable hs.of_norm _).mul_left _

end BerryTabor.Toroidal.FourierLocal
