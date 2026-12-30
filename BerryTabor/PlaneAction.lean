module

public import BerryTabor.LocalProduct
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section


/-!
# Frequency resolution of a cut left symbol

Writing ξ = h s removes the semiclassical integration factor. We keep
the normalization of the real Fourier transform, with frequency s.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d : ℕ} {a : Left.Data d → ℂ}

def profile (a : Left.Data d → ℂ) (h : ℝ) (z : E d × E d) : ℂ :=
  a (h,z.2,h • z.1) * Bilinear.oscillation 1 ⟪z.2,z.1⟫

theorem smooth_profile (ha : ContDiff ℝ ∞ a) (h : ℝ) :
    ContDiff ℝ ∞ (profile a h) := by
  unfold profile Bilinear.oscillation
  have hw : ContDiff ℝ ∞ (fun z : E d × E d => (⟪z.2,z.1⟫:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_fst)
  fun_prop

theorem compact_profile (ka : HasCompactSupport a) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (profile a h) := by
  let g (z : Left.Data d) := (h⁻¹ • z.2.2,z.2.1)
  have hg : Continuous g := by unfold g; fun_prop
  refine HasCompactSupport.of_support_subset_isCompact (ka.image hg) ?_
  rintro ⟨s,x⟩ hx
  have he : a (h,x,h • s) ≠ 0 := left_ne_zero_of_mul hx
  exact ⟨_,subset_closure he,by simp [g,hh.ne']⟩

theorem action (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    {h : ℝ} (hh : 0 < h) (u : Amp d) (x : E d) :
    Left.action a h x u = ∫ s, (𝓕 u) s * profile a h (s,x) := by
  let f (z : E d × E d) := a (h,x,z.2) * u (x+z.1) * Bilinear.oscillation h (-⟪z.2,z.1⟫)
  have ht : Continuous f := by
    have := u.continuous
    unfold f Bilinear.oscillation
    fun_prop (disch := exact Complex.ofReal_ne_zero.mpr hh.ne')
  have hf : Integrable f := by
    have h₁ : Integrable (fun y => u (x+y)) volume := u.integrable.comp_add_left x
    have h₂ : Integrable (fun ξ => a (h,x,ξ)) volume := by
      apply (show Continuous (fun ξ => a (h,x,ξ)) by fun_prop).integrable_of_hasCompactSupport
      exact HasCompactSupport.of_support_subset_isCompact (ka.image (continuous_snd.comp continuous_snd))
        (fun ξ hξ => ⟨(h,x,ξ),subset_closure hξ,rfl⟩)
    refine (h₁.mul_prod h₂).mono ht.aestronglyMeasurable (.of_forall fun z => ?_)
    simp only [f,norm_mul,norm_osc,mul_one]
    rw [mul_comm]
  have he (s : E d) : (∫ y, f (y,h • s)) = (𝓕 u) s * profile a h (s,x) := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq',← integral_mul_const]
    conv_rhs => rw [← integral_add_left_eq_self _ x]
    apply integral_congr_ae
    filter_upwards with y
    have ho : Bilinear.oscillation h (-⟪h • s,y⟫) =
        Complex.exp (((-2 * Real.pi * ⟪x+y,s⟫:ℝ):ℂ) * Complex.I) *
        Bilinear.oscillation 1 ⟪x,s⟫ := by
      unfold Bilinear.oscillation
      rw [← Complex.exp_add,real_inner_smul_left,real_inner_comm y s,inner_add_left]
      congr 1
      push_cast
      have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
      field_simp
      ring
    simp only [f,ho,smul_eq_mul,profile]
    ring
  simp_rw [← he]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
    (f := fun z => ∫ y, f (y,z)) h (hR := hh.le)]
  rw [finrank_euclideanSpace_fin,← integral_prod_symm _ hf]
  change (∫ z, f z) / (h:ℂ)^d = _
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_mul_inv,mul_comm]
  rfl

end BerryTabor.Canonical.Transport.Plane
