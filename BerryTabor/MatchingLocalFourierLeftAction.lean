module

public import BerryTabor.MatchingLocalFourierTail
public import BerryTabor.MatchingLocalFourierPoint
public import BerryTabor.LeftSymbol

@[expose] public section


/-!
# Comparing toroidal and local Euclidean left quantization

The localized chart vector and its Euclidean lift need agree only on
a fixed neighborhood of the output. The discrepancy off that neighborhood
costs an arbitrary positive power of h, uniformly in the parameters.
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

variable {b : Left.Data d → ℂ}

theorem action_eq (a : Amp d) (x : E d) (u : E d → ℂ)
    (hu : Continuous u) (hc : HasCompactSupport u) {h : ℝ} (hh : 0 < h)
    (ha : ∀ ξ, b (h,x,ξ) = a ξ) :
    Left.action b h x u = ∫ y, (𝓕 a) y * u (x+h • y) := by
  let f (z : E d × E d) := a z.2 * u (x+z.1) * Bilinear.oscillation h (-⟪z.2,z.1⟫)
  have ht : Continuous f := by
    have := a.continuous
    unfold f Bilinear.oscillation
    fun_prop (disch := exact Complex.ofReal_ne_zero.mpr hh.ne')
  have hf : Integrable f := by
    have h₁ : Integrable (fun y => u (x+y)) volume :=
      (hu.integrable_of_hasCompactSupport hc).comp_add_left x
    refine (h₁.mul_prod a.integrable).mono ht.aestronglyMeasurable (.of_forall fun z => ?_)
    have ho : ‖Bilinear.oscillation h (-⟪z.2,z.1⟫)‖ = 1 := by
      simp [Bilinear.oscillation,Complex.norm_exp,Complex.div_re,mul_assoc]
    simp only [f,norm_mul,ho,mul_one]
    rw [mul_comm]
  have he (y : E d) : (∫ ξ, f (h • y,ξ)) = (𝓕 a) y * u (x+h • y) := by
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
  simp_rw [← he,Left.action,ha]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
    (f := fun z => ∫ ξ, f (z,ξ)) h (hR := hh.le)]
  rw [finrank_euclideanSpace_fin,← integral_prod _ hf]
  change (∫ z, f z) / (h:ℂ)^d = _
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_mul_inv,mul_comm]
  rfl

theorem point_convolution (a : Amp d) (v : C(Angle d,ℂ))
    (hv : ContDiff ℝ ∞ (v ∘ project)) (x : E d) (h : ℝ)
    {q : Point d → Angle d → ℂ} (ha : ∀ ξ, q (coord d ξ) (torus x) = a ξ) :
    pointValue q v h (torus x) = convolution a v x h := by
  have he (k) : a (momentum h k) = q (latticePoint h k) (torus x) := by
    rw [← ha,momentum,ContinuousLinearEquiv.apply_symm_apply]
  simpa only [pointValue,he] using (convolution_sum a v hv x h).tsum_eq

theorem action_compare (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ x : E d,
      ∀ q : Point d → Angle d → ℂ, (∀ ξ, q (coord d ξ) (torus x) = b (h,x,ξ)) →
      ∀ v : C(Angle d,ℂ), ContDiff ℝ ∞ (v ∘ project) →
      ∀ u : E d → ℂ, Continuous u → HasCompactSupport u →
      (∀ y : E d, ‖y‖ < r → v (torus (x+y)) = u (x+y)) →
      ∀ D : ℝ, 0 ≤ D → (∀ z, ‖u z‖ ≤ D) →
      ‖pointValue q v h (torus x) - Left.action b h x u‖ ≤ C*h^N*(‖v‖+D) := by
  let b' (z : (ℝ × E d) × E d) := b (z.1.1,z.1.2,z.2)
  have hb' : ContDiff ℝ ∞ b' := hb.comp (by fun_prop)
  have hc' : HasCompactSupport b' :=
    HasCompactSupport.of_support_subset_isCompact
      (hcb.image (show Continuous (fun z : Left.Data d => ((z.1,z.2.1),z.2.2)) by fun_prop))
      (fun z hz => ⟨_,subset_closure hz,rfl⟩)
  obtain ⟨S,hS,hs⟩ := Morse.compact_range hc' hb'
  obtain ⟨B,hB,hu⟩ := moment_bound hS N
  refine ⟨B/r^N,by positivity,?_⟩
  intro h hh x q hq v hv u hc hk he D hD hd
  let a := Morse.bundled hc' hb' (h,x)
  rw [point_convolution a v hv x h hq,action_eq a x u hc hk hh (fun _ => rfl)]
  let w (y : E d) := v (torus (x+h • y))
  let z (y : E d) := u (x+h • y)
  have hw : Continuous w :=
    v.continuous.comp (torus_continuous.comp (show Continuous (fun y : E d => x+h • y) by fun_prop))
  have hz : Continuous z := by unfold z; fun_prop
  have hi {g : E d → ℂ} (hg : Continuous g) {M : ℝ} (hm : ∀ y, ‖g y‖ ≤ M) :
      Integrable (fun y => (𝓕 a) y * g y) := by
    refine ((𝓕 a).integrable.norm.mul_const M).mono'
      ((𝓕 a).continuous.mul hg).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hm y) (norm_nonneg _)
  have hv' := hi hw (fun y => v.norm_coe_le_norm (torus (x+h • y)))
  have hu' := hi hz (fun y => hd (x+h • y))
  unfold convolution
  rw [← integral_sub hv' hu']
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi' := ((𝓕 a).integrable_pow_mul volume N).mul_const (h^N / r^N * (‖v‖+D))
  refine (integral_mono (hv'.sub hu').norm hi' ?_).trans ?_
  · intro y
    change ‖(𝓕 a) y * w y - (𝓕 a) y * z y‖ ≤ ‖y‖^N * ‖(𝓕 a) y‖ * (h^N/r^N * (‖v‖+D))
    by_cases hl : ‖h • y‖ < r
    · have h0 : w y = z y := he _ hl
      rw [h0,sub_self,norm_zero]
      positivity
    have hm : 1 ≤ ‖y‖^N * (h^N / r^N) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,← mul_pow,mul_comm]
      rw [norm_smul,Real.norm_of_nonneg hh.le] at hl
      exact pow_le_pow_left₀ hr.le (le_of_not_gt hl) _
    rw [← mul_sub,norm_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (v.norm_coe_le_norm _) (hd _))) (norm_nonneg _)).trans ?_
    exact (le_mul_of_one_le_left (by positivity) hm).trans_eq (by ring)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (hu a (hs _)) (by positivity)).trans_eq (by ring)

end BerryTabor.Toroidal.FourierLocal
