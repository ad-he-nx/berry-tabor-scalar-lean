module

public import BerryTabor.CanonicalAux

@[expose] public section


/-! # The configuration variable supplies all missing auxiliary derivatives -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

open Critical (axis gradient Base Param)
open Bilinear (split)
open Real (pi)


def reset (t : ℝ) (u : Point m) (g : Fin m → ℝ) :=
  restore (u.1 + (t/(2*Real.pi)) • (WithLp.toLp 2 g : E m),u.2)

theorem shift_gradient (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) (u : Point m) (g : Fin m → ℝ) :
    gradient (exponent S t) (reset t u g) =
      gradient (exponent S t) (restore u) + g := by
  funext i
  rw [Pi.add_apply,gradient_formula hs,gradient_formula hs,reset,rearrange_restore,
    rearrange_restore,column_gradient hs t _ _ u.2,column_gradient hs t _ _ u.2]
  simp only [real_inner_smul_left,inner_sub_left,inner_add_left,Critical.axis,
    EuclideanSpace.inner_basisFun_real]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

theorem exponent_regular (hs : ContDiff ℝ ∞ S) (ht : t ≠ 0) :
    Critical.Regular univ (exponent S t) := by
  intro u _ _
  let f := reset t (rearrange u)
  have he : f 0 = u := by simp [f,reset,restore_rearrange]
  have ht' : ContDiff ℝ ∞ f := by
    have hc : ContDiff ℝ ∞ (fun g : Fin m → ℝ => (WithLp.toLp 2 g : E m)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.contDiff
    unfold f reset restore
    fun_prop

  have hc := Critical.gradient_smooth (exponent_smooth hs t)
  have hd := ((hc.differentiable (by simp)) (f 0)).hasFDerivAt.comp 0
    ((ht'.differentiable (by simp)) 0).hasFDerivAt
  have hh : gradient (exponent S t) ∘ f = fun g => gradient (exponent S t) u + g := by
    funext g
    simp only [Function.comp_apply,f,shift_gradient hs ht,restore_rearrange]
  rw [hh,he] at hd
  have hi := hd.unique ((hasFDerivAt_id _).const_add (gradient (exponent S t) u))
  intro g
  exact ⟨_,DFunLike.congr_fun hi g⟩

end BerryTabor.Canonical
