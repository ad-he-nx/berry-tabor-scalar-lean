module

public import BerryTabor.RareCriticalSlice

@[expose] public section


/-!
# One-order gain for a vanishing principal amplitude

The term divisible by h is explicit. Every remaining term contains
a derivative of the phase, so one auxiliary integration by parts
gives the same factor of h with the same compact support.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

open Nonstationary (Variables directional wave osc)

variable {m n : ℕ} {C : Chart n m}

theorem osc_combination {φ : Variables m → ℝ} (h : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (c d : ℂ)
    {f : Variables m → ℂ} {g : Fin m → Variables m → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hg' : ∀ i, HasCompactSupport (g i)) :
    osc volume φ (fun y => c * f y + d * ∑ i, g i y) h =
      c * osc volume φ f h + d * ∑ i, osc volume φ (g i) h := by
  have hi (i) : Integrable (fun y => g i y * wave φ h y) :=
    Nonstationary.integrable hφ (hg i) (hg' i) h
  have he (y) : (c * f y + d * ∑ i, g i y) * wave φ h y =
      c * (f y * wave φ h y) + d * ∑ i, g i y * wave φ h y := by
    rw [add_mul,mul_assoc,mul_assoc,Finset.sum_mul]
  simp only [osc,he]
  rw [integral_add ((Nonstationary.integrable hφ hf hf' h).const_mul c)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul d),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]

namespace Vanishing

variable (A : Vanishing C)

theorem gain (x : Variables n) {h : ℝ} (hh : 0 < h) :
    osc volume (phaseAt C x) (slice A.a h x) h =
      h * osc volume (phaseAt C x) (slice A.lower h x) h := by
  let ψ := phaseAt C x
  let f := slice (A.coefficient (timeAxis m)) h x
  let c (i : Fin m) := slice (A.coefficient (gradAxis i)) h x
  let g (i : Fin m) (y : Variables m) := (fderiv ℝ ψ y (axis i)) • c i y
  let r (i : Fin m) := directional (c i) (axis i)
  have hψ := phaseAt_smooth C x
  have hv := A.consistent_coefficient (timeAxis m)
  have hf : ContDiff ℝ ∞ f := hv.smooth h x
  have hf' : HasCompactSupport f := hv.compact h x
  have hc (i) : ContDiff ℝ ∞ (c i) := (A.consistent_coefficient _).smooth h x
  have hc' (i) : HasCompactSupport (c i) := (A.consistent_coefficient _).compact h x
  have hg (i) : ContDiff ℝ ∞ (g i) :=
    ((hψ.fderiv_right (by simp)).clm_apply contDiff_const).smul (hc i)
  have hg' (i) : HasCompactSupport (g i) :=
    HasCompactSupport.of_support_subset_isCompact (hc' i)
      (fun y hy => by_contra (fun hn => hy (by
        change _ • c i y = _
        rw [image_eq_zero_of_notMem_tsupport hn,smul_zero])))
  have hr (i) : ContDiff ℝ ∞ (r i) := Nonstationary.directional_smooth (hc i) _
  have hr' (i) : HasCompactSupport (r i) := Nonstationary.directional_compact (hc' i) _
  have ha : slice A.a h x = fun y => (h:ℂ) * f y + 1 * ∑ i, g i y := by
    funext y
    rw [one_mul]
    change A.a (h,x,y) = _
    rw [A.resolution]
    simp only [ψ,g,phaseAt_derivative,Complex.real_smul]
    rfl
  have hb : slice A.lower h x = fun y => (1:ℂ) * f y + Complex.I * ∑ i, r i y := by
    funext y
    rw [one_mul]
    refine congrArg (_ + ·) ?_
    apply congrArg (Complex.I * ·)
    exact Finset.sum_congr rfl fun i _ =>
      congrFun (slice_derivative (A.consistent_coefficient _) h x i) y
  have step (i) : osc volume (phaseAt C x) (g i) h = Complex.I * h * osc volume (phaseAt C x) (r i) h :=
    Nonstationary.one_step volume hψ (hc i) (hc' i) hh _
  rw [ha,hb,osc_combination h hψ _ _ hf hf' hg hg',osc_combination h hψ _ _ hf hf' hr hr']
  simp_rw [step]
  rw [← Finset.mul_sum]
  ring

end Vanishing
end BerryTabor.Critical
