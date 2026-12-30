module

public import BerryTabor.MorseJacobian
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section


/-! # Second derivative under a nonlinear change at a critical point -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {f : E m → ℝ} (c : Morse.Chart f)

theorem second_in_chart (hf : ContDiff ℝ ∞ f) (hz : fderiv ℝ f 0 = 0)
    (v w : E m) :
    fderiv ℝ (fderiv ℝ (form c.q)) 0 v w =
      fderiv ℝ (fderiv ℝ f) 0 (fderiv ℝ c.e 0 v) (fderiv ℝ c.e 0 w) := by
  let L := fderiv ℝ c.e 0
  have he : fderiv ℝ (form c.q) =ᶠ[𝓝 0]
      fun x => (fderiv ℝ f (c.e x)).comp (fderiv ℝ c.e x) := by
    have hg : form c.q =ᶠ[𝓝 0] fun x => f (c.e x) - f 0 := by
      filter_upwards [c.opened.mem_nhds c.center] with x hx
      rw [c.exact_form x hx,add_sub_cancel_left]
    filter_upwards [c.opened.mem_nhds c.center,eventually_eventually_nhds.mpr hg] with x hx hy
    have hd := (hf.differentiable (by simp) (c.e x)).hasFDerivAt.comp x
      ((c.smooth x hx).differentiableAt (by simp)).hasFDerivAt
    exact ((hd.sub_const (f 0)).congr_of_eventuallyEq hy).fderiv
  have hp := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (c.e 0)).hasFDerivAt
  have hc := c.smooth 0 c.center
  have hi := HasFDerivAt.comp (G := E m →L[ℝ] ℝ) 0 hp (hc.differentiableAt (by simp)).hasFDerivAt
  have hj := ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hi.clm_comp hj).congr_of_eventuallyEq he
  rw [hh.fderiv]
  change ((fderiv ℝ f (c.e 0)) (fderiv ℝ (fderiv ℝ c.e) 0 v w) +
    fderiv ℝ (fderiv ℝ f) (c.e 0) (L v) (L w)) = _
  rw [c.origin,hz,zero_apply,zero_add]

end BerryTabor.Canonical.PhaseBridge
