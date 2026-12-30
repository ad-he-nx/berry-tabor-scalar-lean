module

public import BerryTabor.CanonicalAngleFourier
public import BerryTabor.StationaryFamilyTopology

@[expose] public section


/-!
# Lattice differences in the angular integral

For J − I = −h w the unit-period phase is −2π times the pairing
of the angular variable with w. This is the forward transform.
-/

noncomputable section

namespace BerryTabor.Canonical
open Stationary MeasureTheory
open scoped FourierTransform ContDiff RealInnerProductSpace

theorem angular_fourier {m : ℕ} {a : Actions m → ℂ}
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    {h : ℝ} (hh : 0 < h) (I J w : E m) (he : J-I = -(h • w)) :
    angularIntegral a h I J = 𝓕 (Morse.bundled hk ha (h,I,J)) w := by
  rw [angularIntegral,SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with θ
  rw [he,inner_neg_right,real_inner_smul_right,smul_eq_mul,mul_comm]
  change Bilinear.oscillation h (-(h * ⟪θ,w⟫)) * a ((h,I,J),θ) =
    Complex.exp _ * a ((h,I,J),θ)
  unfold Bilinear.oscillation
  congr 2
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

end BerryTabor.Canonical
