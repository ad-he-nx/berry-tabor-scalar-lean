module

public import BerryTabor.CanonicalEmission

@[expose] public section


/-! # Subtracting the leaf energy in a local graph state -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}


variable {a c : Input m → ℂ}
def remainder (H : E m → ℝ) (a c : Input m → ℂ) (u : Input m) :=
  c u - (H u.2.2.2 : ℂ) * a u

theorem remainder_smooth (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    {H : E m → ℝ} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (remainder H a c) := by
  apply hc.sub
  apply ContDiff.mul _ ha
  exact Complex.ofRealCLM.contDiff.comp
    (hH.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

theorem remainder_compact (ha : HasCompactSupport a) (hc : HasCompactSupport c)
    (H : E m → ℝ) : HasCompactSupport (remainder H a c) :=
  hc.sub (ha.mul_left)

theorem integrable_state (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (t h : ℝ) (x J : E m) :
    Integrable (fun η : E m => Left.wave (phase S t) a h (η,J) x) := by
  have hh : Continuous (fun η : E m => Left.wave (phase S t) a h (η,J) x) := by
    have hh := ha.continuous
    have hg := (smooth_phase hs t).continuous
    unfold Left.wave Bilinear.oscillation
    fun_prop
  apply hh.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (hc.image continuous_snd.snd.fst) ?_

  intro η hη
  have hh : a (h,x,η,J) ≠ 0 := left_ne_zero_of_mul hη
  exact ⟨(h,x,η,J),subset_closure hh,rfl⟩

theorem state_remainder (hs : ContDiff ℝ ∞ S)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (H : E m → ℝ) (t h : ℝ) (J x : E m) :
    state S t (remainder H a c) h J x =
    state S t c h J x - (H J : ℂ) * state S t a h J x := by
  rw [state,state,state,← integral_const_mul,
    ← integral_sub (integrable_state hs hc hcc t h x J)
      ((integrable_state hs ha hca t h x J).const_mul (H J : ℂ))]
  simp only [Left.wave,remainder,sub_mul,mul_assoc]

end BerryTabor.Canonical

