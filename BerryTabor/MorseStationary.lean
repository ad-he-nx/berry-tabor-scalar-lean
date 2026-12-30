module

public import BerryTabor.MorseAmplitude
public import BerryTabor.StationaryGerm

@[expose] public section


/-! # Local stationary phase for smooth, possibly nonquadratic phases -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {f : E m → ℝ}

open Real
open Complex hiding exp continuous_exp

def wave (f : E m → ℝ) (a : E m → ℂ) (h : ℝ) : ℂ :=
  ∫ x, a x * cexp (I * π * (f x - f 0) / h)

namespace Chart
variable (c : Chart f) {a : E m → ℂ}

theorem change (hs : tsupport a ⊆ c.domain) (h : ℝ) :
    wave f a h = ∫ x, c.pull a x * cexp (I * π * form c.q x / h) := by
  let g := fun x => a x * cexp (I * π * (f x - f 0) / h)
  have he : Function.support g ⊆ c.e '' c.D := by
    intro x hx
    apply hs
    apply subset_closure
    intro hz
    exact hx (show g x = 0 by dsimp only [g]; rw [hz,zero_mul])
  have hd : ∀ x ∈ c.D, HasFDerivWithinAt c.e (fderiv ℝ c.e x) c.D x :=
    fun x hx => ((c.smooth x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  change (∫ x, g x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.e '' c.D)
    (fun x hx => by_contra fun h' => hx (he h')),
    integral_image_eq_integral_abs_det_fderiv_smul volume c.opened.measurableSet hd
      (c.e.injOn.mono c.source) g]
  rw [← integral_indicator c.opened.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ c.D
  · simp only [pull,indicator_of_mem hx,density,g,c.exact_form x hx,ofReal_add,add_sub_cancel_left,
      Complex.real_smul,mul_assoc]
  · simp [pull,hx]

theorem stationary_phase (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    let b := c.amplitude ha hs hd
    ‖wave f a h / prefactor (width c.q h) -
        ∑ j ∈ Finset.range k, (h:ℂ)^j * jet c.q b j‖ ≤
      mass ((lap c.q ^ k) b) * h ^ k := by
  intro b
  rw [c.change hs]
  apply Stationary.stationary_phase c.q b _ k hh
  intro i
  rcases c.signs i with hi|hi <;> rw [hi] <;> norm_num

end Chart
end BerryTabor.Morse
