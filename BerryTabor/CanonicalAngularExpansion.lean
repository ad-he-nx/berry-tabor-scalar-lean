module

public import BerryTabor.CanonicalMotion

@[expose] public section


/-! # Exact lattice values and the principal term in the uniform expansion -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary Stationary.Profile Toroidal IntegralActions Filter Set Topology
open Rare.Box (Label)
open scoped ContDiff FourierTransform

variable {m : ℕ}


variable {a : Actions m → ℂ} (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)

def angularExpansion (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    Expansion (E m) (Label m) :=
  (Profile.start ha hk).expansion center motion motion_norm

include ha hk

theorem angularExpansion_value (θ : Offset m) {h : ℝ} (hh : 0 < h) (z w : Label m) :
    (angularExpansion ha hk).value h (Stationary.midpoint θ h z w) w =
      angularIntegral a h (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z) := by
  rw [angular_fourier ha hk hh _ _ _ (shifted_difference θ h z w)]
  change 𝓕 ((Profile.start ha hk).bundle
    (center (Stationary.midpoint θ h z w) + (h * factor w) • motion w,motion w)) _ = _
  rw [shifted_midpoint]
  rfl

theorem angularExpansion_zero (x : E m) (w : Label m) :
    (angularExpansion ha hk).coeff 0 x w =
      𝓕 (Morse.bundled hk ha (0,x,x)) (integerAction m w) := by
  simp only [angularExpansion,Profile.expansion,Profile.coeff_zero,pow_zero,one_mul,
    Profile.val,zero_smul,add_zero]
  rfl

end BerryTabor.Canonical