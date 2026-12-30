module

public import BerryTabor.TransportPair
public import BerryTabor.OverlapColumn

@[expose] public section


/-! # Exact physical reading of the covered stationary product -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Packet
open Stationary MeasureTheory Set Topology Filter Cross Toroidal Integral
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {X : Type} {L R : Set (E d)} {S T : Set X}
  {physical : E d × E d → X}
  (A : Packet physical L S) (B : Packet physical R T)

theorem scalar {h : ℝ} (hh : 0 < h) (I J : E d) :
    inner ℂ (A.col h I) (B.col h J) =
      Integral.value (delta A.φ B.φ) (product A.a B.a A.t B.t) h I J := by
  let p := (h,I,J)
  let a := product A.a B.a A.t B.t
  let φ := delta A.φ B.φ
  let f (v : Integration d) := Integral.slice a p v * Nonstationary.wave (Integral.slice φ p) h v
  have hc : Continuous f :=
    ((family (product_smooth A.regular B.regular A.t B.t)).smooth p).continuous.mul
      (Nonstationary.wave_smooth ((family (delta_smooth A.smooth B.smooth)).smooth p) h).continuous
  have hk : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((product_compact A.compact B.compact A.t B.t).image continuous_snd) ?_
    intro v hv
    exact ⟨(p,v),subset_closure (left_ne_zero_of_mul hv),rfl⟩
  change _ = (∫ v, f v) / (h:ℂ)^d
  rw [col,col,inner_smul_left,inner_smul_right,← mul_assoc,scales A.pos B.pos hh,
    L2.inner_def,integrate_order f hc hk,div_mul_eq_mul_div,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [(A.mem h I).coeFn_toLp,(B.mem h J).coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply',emit,emit,← integral_conj,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [Left.wave,Left.wave,characters]
  change _ = (Integral.scale d A.t B.t * _) * _
  simp only [mul_assoc,Nonstationary.wave,Integral.slice,delta,p,φ]

variable (θ : Offset d)

def localized (h : Covered θ (delta A.φ B.φ) (product A.a B.a A.t B.t)) : Localized θ where
  φ := delta A.φ B.φ
  a := product A.a B.a A.t B.t
  smooth := delta_smooth A.smooth B.smooth
  regular := product_smooth A.regular B.regular A.t B.t
  compact := product_compact A.compact B.compact A.t B.t
  covered := h

end BerryTabor.Canonical.Transport.Packet
