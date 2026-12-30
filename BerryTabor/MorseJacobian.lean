module

public import BerryTabor.MorseChart
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section


/-! # Smoothness of the density in Morse coordinates -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {f : E m → ℝ}


theorem det_smooth : ContDiff ℝ ∞ (fun T : E m →L[ℝ] E m => T.det) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let B := b.toBasis
  let M := (LinearMap.toMatrix B B).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  have he (T : E m →L[ℝ] E m) : T.det = (M T).det :=
    (LinearMap.det_toMatrix B _).symm
  have hc (i j : Fin m) : ContDiff ℝ ∞ (fun T => M T i j) := by
    let L : (E m →L[ℝ] E m) →ₗ[ℝ] ℝ := {
      toFun := fun T => M T i j
      map_add' := by simp
      map_smul' := by simp }
    exact L.toContinuousLinearMap.contDiff
  simp only [he,Matrix.det_apply']
  exact ContDiff.sum (fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hc (σ i) i))

namespace Chart
variable (c : Chart f)

def density (x : E m) := |(fderiv ℝ c.e x).det|

theorem det_ne_zero {x : E m} (hx : x ∈ c.D) : (fderiv ℝ c.e x).det ≠ 0 := by
  have ha := ((c.inverse x hx).differentiableAt (by simp)).hasFDerivAt
  have hb := ((c.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  have he : c.e.symm ∘ c.e =ᶠ[𝓝 x] id :=
    (c.opened.eventually_mem hx).mono (fun y hy => c.e.left_inv (c.source hy))
  have hi := (ha.comp x hb).congr_of_eventuallyEq he.symm
  have hh := congrArg (fun T : E m →L[ℝ] E m => T.det) hi.fderiv
  simp only [fderiv_id,ContinuousLinearMap.det,ContinuousLinearMap.coe_id,LinearMap.det_id] at hh
  change (1:ℝ) = LinearMap.det ((fderiv ℝ c.e.symm (c.e x)).toLinearMap.comp (fderiv ℝ c.e x).toLinearMap) at hh
  rw [LinearMap.det_comp] at hh
  intro h
  change LinearMap.det _ = 0 at h
  rw [h,mul_zero] at hh
  exact one_ne_zero hh

theorem smooth_density {x : E m} (hx : x ∈ c.D) : ContDiffAt ℝ ∞ c.density x :=
  (det_smooth.contDiffAt.comp x ((c.smooth x hx).fderiv_right (m := ∞) (by simp))).abs
    (c.det_ne_zero hx)

end Chart
end BerryTabor.Morse
