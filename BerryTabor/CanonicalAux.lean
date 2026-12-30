module

public import BerryTabor.CanonicalPatch
public import BerryTabor.CanonicalColumn

@[expose] public section


/-! # The sheared column as a regular phase in the auxiliary coordinates -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

open Critical (axis gradient Base Param)
open Bilinear (split)
open Real (pi)


abbrev Coords (m : ℕ) := Base (m+m) m

def rearrange (u : Coords m) : Point m := ((split m u.1).1,u.2,(split m u.1).2)

def restore (r : Point m) : Coords m := ((split m).symm (r.1,r.2.2),r.2.1)

theorem rearrange_restore (r : Point m) : rearrange (restore r) = r := by
  simp [rearrange,restore]

theorem restore_rearrange (u : Coords m) : restore (rearrange u) = u := by
  simp [rearrange,restore]

def exponent (S : E m × E m → ℝ) (t : ℝ) (u : Coords m) :=
  (2 * Real.pi) * phase S t (rearrange u)

theorem exponent_smooth (hs : ContDiff ℝ ∞ S) (t : ℝ) :
    ContDiff ℝ ∞ (exponent S t) := by
  apply contDiff_const.mul
  apply (smooth_phase hs t).comp
  unfold rearrange
  fun_prop

theorem gradient_formula (hs : ContDiff ℝ ∞ S) (t : ℝ) (u : Coords m) (i : Fin m) :
    gradient (exponent S t) u i = (2 * Real.pi) *
      fderiv ℝ (phase S t) (rearrange u) (0,Critical.axis i,0) := by

  have hd := ((split m).toContinuousLinearMap.hasFDerivAt.comp u
    (hasFDerivAt_fst (𝕜 := ℝ) (p := u)))
  have hr := hd.fst.prodMk (hasFDerivAt_snd.prodMk hd.snd)
  have he := (((smooth_phase hs t).differentiable (by simp)) (rearrange u)).hasFDerivAt
  have hh := (HasFDerivAt.comp (f := rearrange) u he hr).const_mul (2 * Real.pi)
  rw [Critical.gradient,show fderiv ℝ (exponent S t) u = _ from hh.fderiv]
  simp [ContinuousLinearMap.comp_apply]

theorem column_gradient (hs : ContDiff ℝ ∞ S) (t : ℝ) (x v : E m) (y : E m × E m) :
    fderiv ℝ (phase S t) (x,y) (0,v,0) =
      fderiv ℝ S y (v,0) - ⟪t⁻¹ • (y.1-x),v⟫ := by
  have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y))).fst.sub hasFDerivAt_fst
  have hd := ((hs.differentiable (by simp)) y).hasFDerivAt
  have hg := HasFDerivAt.comp (f := Prod.snd) (x,y) hd
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
  have hh := hg.sub ((hu.inner ℝ hu).const_mul ((2*t)⁻¹))
  rw [show fderiv ℝ (phase S t) (x,y) = _ from hh.fderiv]
  change fderiv ℝ S y (v,0) - (2*t)⁻¹ *
    (⟪y.1-x,v-0⟫ + ⟪v-0,y.1-x⟫) = _
  rw [sub_zero,real_inner_comm (y.1-x) v,real_inner_smul_left,mul_inv_rev]
  ring

end BerryTabor.Canonical

