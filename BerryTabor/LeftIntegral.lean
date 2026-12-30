module

public import BerryTabor.LeftSymbol

@[expose] public section


/-! # Exact action on an integral of oscillatory kernels -/
noncomputable section
namespace BerryTabor.Left
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {φ : E m × Z → ℝ} {a : Params m Z → ℂ} {b : Data m → ℂ}

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsLocallyFiniteMeasure ν]

def packet (φ : E m × Z → ℝ) (a : Params m Z → ℂ) (h : ℝ) (x : E m) :=
  ∫ z, wave φ a h z x ∂ν

def joint (φ : E m × Z → ℝ) (a : Params m Z → ℂ) (b : Data m → ℂ)
    (h : ℝ) (x : E m) (r : E m × E m) (z : Z) :=
  b (h,x,r.2) * wave φ a h z (x + r.1) * Bilinear.oscillation h (-⟪r.2,r.1⟫)

theorem integrable (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (h : ℝ) (x : E m) :
    Integrable (Function.uncurry (joint φ a b h x)) (volume.prod ν) := by
  have hc : Continuous (Function.uncurry (joint φ a b h x)) := by
    have hc := ha.continuous
    have hd := hb.continuous
    have he := hφ.continuous
    unfold Function.uncurry joint wave Bilinear.oscillation
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  let g (u : Params m Z × E m × E m) := (u.2,u.1.2.2)
  refine HasCompactSupport.of_support_subset_isCompact ((product_compact hca hcb).image
    (show Continuous g by unfold g; fun_prop)) ?_

  rintro ⟨r,z⟩ hu
  refine ⟨((h,x,z),r),subset_closure ?_,rfl⟩
  have he : b (h,x,r.2) * wave φ a h z (x + r.1) ≠ 0 := left_ne_zero_of_mul hu
  exact mul_ne_zero (left_ne_zero_of_mul he) (left_ne_zero_of_mul (right_ne_zero_of_mul he))

theorem interchange (hφ : ContDiff ℝ ∞ φ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (h : ℝ) (x : E m) :
    action b h x (packet ν φ a h) = ∫ z, action b h x (wave φ a h z) ∂ν := by
  have he := integral_integral_swap (integrable ν hφ ha hca hb hcb h x)
  simp only [joint,integral_mul_const,integral_const_mul] at he
  simp only [action,packet,integral_div]
  rw [he]

end BerryTabor.Left

