module

public import BerryTabor.Rephase

@[expose] public section


/-! # The cut chirp transform as a compact pseudodifferential operator -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open Bilinear (oscillation)

variable {d : ℕ} {φ : Point d → ℝ} {S : E d × E d → ℝ} {A : Input d → ℂ}
    {k : ℝ × E d → ℂ} {χ : E d → ℂ} {t : ℝ}

theorem test_shift (hS : ContDiff ℝ ∞ S) (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (t h : ℝ) (J y x : E d) :
    test S t φ A h J y = ∫ v, ∫ z,
      A (h,x+v,z,J) * oscillation h (φ (x+v,z,J) - phase S t (x+v,y,J)) := by
  let f (b : E d × E d) := A (h,b.1,b.2,J) *
    oscillation h (φ (b.1,b.2,J) - phase S t (b.1,y,J))
  have hi : Integrable f (volume.prod volume) := by
    have hu : Continuous f := by
      have hp := (smooth_phase hS t).continuous
      have hf := hφ.continuous
      have hh := ha.continuous
      unfold f Bilinear.oscillation
      fun_prop
    apply hu.integrable_of_hasCompactSupport
    let r (a : Input d) := (a.2.1,a.2.2.1)
    refine HasCompactSupport.of_support_subset_isCompact
      (hc.image (show Continuous r by unfold r; fun_prop)) ?_
    intro b hb
    exact ⟨(h,b.1,b.2,J),subset_closure (left_ne_zero_of_mul hb),rfl⟩
  change (∫ b, f b) = _
  rw [Measure.volume_eq_prod,integral_prod f hi]
  exact (integral_add_left_eq_self (μ := volume) (fun u => ∫ z, f (u,z)) x).symm

theorem action_iterated (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    {b : Left.Data d → ℂ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (h : ℝ) (J x : E d) :
    Left.action b h x (emit φ A h J) =
      (∫ w, ∫ v, b (h,x,w) * emit φ A h J (x+v) * oscillation h (-⟪w,v⟫)) / (h:ℂ)^d := by
  have he := (Left.integrable (volume.prod (Measure.dirac J)) hφ ha hc hb hbc h x).integral_prod_left
  simp only [Function.uncurry_apply_pair,Left.joint,integral_mul_const,integral_const_mul] at he
  rw [funext (emit_eq hφ ha h J)]
  unfold Left.action
  rw [Measure.volume_eq_prod,integral_prod_symm]
  · rw [← Measure.volume_eq_prod]
    exact he

theorem inner_action (hS : ContDiff ℝ ∞ S) (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (k : ℝ × E d → ℂ) (χ : E d → ℂ) (ht : t ≠ 0) (h : ℝ) (J x w : E d) :
    (∫ v, symbol k χ t (h,x,w) * emit (tilted φ t) A h J (x+v) *
      oscillation h (-⟪w,v⟫)) * oscillation h (-chirp t x) =
    k (h,x) * (χ (t • w) * test S t φ A h J (t • w) *
      oscillation h (phase S t (x,t • w,J))) := by
  rw [test_shift hS hφ ha hc t h J (t • w) x]
  simp only [emit,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with z
  simp only [Left.wave,symbol]
  rw [mul_assoc, mul_assoc]
  simp only [mul_assoc,← Left.character,← add_assoc,phase_identity S φ ht]

theorem action_eq (hS : ContDiff ℝ ∞ S) (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ht : 0 < t) (h : ℝ) (J x : E d) :
    Left.action (symbol k χ t) h x (emit (tilted φ t) A h J) *
      oscillation h (-chirp t x) = synthesis S t φ A k χ h J x := by
  rw [action_iterated (tilted_smooth hφ t) ha hc (symbol_smooth hk hχ t)
      (symbol_compact hkc hχc ht.ne'), div_mul_eq_mul_div,← integral_mul_const]
  simp_rw [inner_action hS hφ ha hc k χ ht.ne']
  let f (y : E d) := χ y * test S t φ A h J y * oscillation h (phase S t (x,y,J))
  have hu := Measure.integral_comp_smul_of_nonneg volume f t (hR := ht.le)
  rw [finrank_euclideanSpace_fin,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow] at hu
  rw [integral_const_mul]
  change (k (h,x) * ∫ w, f (t • w)) / (h:ℂ)^d =
    k (h,x) * ((t:ℂ)^d)⁻¹ * ((∫ y, f y) / (h:ℂ)^d)
  rw [hu]
  ring

end BerryTabor.Canonical.Transport.Rephase
