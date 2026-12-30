module

public import BerryTabor.CanonicalKernel
public import BerryTabor.BilinearZero
public import BerryTabor.BilinearChange

@[expose] public section


/-! # Eliminating the input angle and action at a fixed incoming momentum -/
noncomputable section
namespace BerryTabor.Canonical
open Bilinear Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

abbrev Point (m : ℕ) := E m × E m × E m
variable {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m} {a : Point m × E m × E m → ℂ}

def translated (S : E m × E m → ℝ) (u : Point m × E m) :=
  S (u.1.2.1,u.1.2.2+u.2)

theorem translated_smooth (hs : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (translated S) := by
  unfold translated
  fun_prop

theorem incoming (h : GeneratedAt q p t z S y) (x : E m) :
    mean (translated S) ((x,y),0) = (z y).1 := by
  have he (v : E m) :
      ⟪mean (translated S) ((x,y),0),v⟫ = ⟪(z y).1,v⟫ := by
    change InnerProductSpace.toDual ℝ (E m) (mean (translated S) ((x,y),0)) v = _
    rw [mean,LinearIsometryEquiv.apply_symm_apply,quotient_zero]
    let r : Point m × E m := ((x,y),0)
    let L (w : Point m × E m) := (w.1.2.1,w.1.2.2+w.2)

    have hg : HasFDerivAt S (form p z y) (L r) := by
      simpa only [L,r,add_zero] using h.2.2
    have hu := hasFDerivAt_fst (𝕜 := ℝ) (p := r)
    have hd := HasFDerivAt.comp (f := L) r hg
      (hu.snd.fst.prodMk (hu.snd.snd.add hasFDerivAt_snd))
    rw [show fderiv ℝ (translated S) ((x,y),0) = _ from hd.fderiv]
    change ⟪p (z y),(0 : Point m).2.1⟫ + ⟪(z y).1,(0 : Point m).2.2 + v⟫ = _
    simp
  have hd := he (mean (translated S) ((x,y),0) - (z y).1)
  have hh : ⟪mean (translated S) ((x,y),0) - (z y).1,mean (translated S) ((x,y),0) - (z y).1⟫ = 0 := by
    rw [inner_sub_left,hd,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

theorem mode_identity (S : E m × E m → ℝ) (t : ℝ) (u : Point m) (r : E m × E m) :
    kernel S t ((u.1,r.2),u.2.1,u.2.2+r.1) + ⟪r.2,u.2.2⟫ =
    phase S t u + (translated S (u,r.1) - translated S (u,0) - ⟪r.2,r.1⟫) := by
  simp only [kernel,phase,translated,add_zero,inner_add_right]
  abel

end BerryTabor.Canonical
