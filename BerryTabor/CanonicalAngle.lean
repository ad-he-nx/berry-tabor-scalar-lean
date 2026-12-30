module

public import BerryTabor.FiberChart
public import BerryTabor.CanonicalDoublePair

@[expose] public section


/-! # The angle of a pair of nearby actions -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

open Fiber
abbrev PairBase (m : ℕ) := ℝ × E m × E m
abbrev Actions (m : ℕ) := PairBase m × E m

def averageAngle (S : E m × E m → ℝ) (u : Actions m) :=
  Bilinear.mean (translated S) ((0,u.2,u.1.2.1),u.1.2.2-u.1.2.1)

theorem angle_smooth (hs : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (averageAngle S) := by
  apply (Bilinear.mean_smooth (translated_smooth hs)).comp
  fun_prop

theorem action_difference (hs : ContDiff ℝ ∞ S) (h : ℝ) (η I J : E m) :
    S (η,J) - S (η,I) = ⟪averageAngle S ((h,I,J),η),J-I⟫ := by
  rw [averageAngle,Bilinear.mean_dot (translated_smooth hs)]
  simp [translated]

def marker (y : E m × E m) : Actions m := ((0,y.2,y.2),y.1)

theorem angle_first (hg : GeneratedAt q p t z S y) :
    averageAngle S (marker y) = (z y).1 := by
  simp only [averageAngle,marker,sub_self]
  exact incoming hg _

theorem angle_derivative (hs : ContDiff ℝ ∞ S)
    (hg : ∀ᶠ u in 𝓝 y, GeneratedAt q p t z S u) (v : E m) :
    fderiv ℝ (averageAngle S) (marker y) (0,v) = (fderiv ℝ z y (v,0)).1 := by

  have he : averageAngle S ∘ marker =ᶠ[𝓝 y] fun x => (z x).1 :=
    hg.mono fun _ hu => angle_first hu
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hg' := hasFDerivAt_snd (𝕜 := ℝ) (p := y)
  have hm := ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) y).prodMk (hg'.prodMk hg')).prodMk hf
  have hh := HasFDerivAt.comp (f := marker) y
    (((angle_smooth hs).differentiable (by simp)) (marker y)).hasFDerivAt hm
  have hi := (hg.self_of_nhds.1.1.differentiableAt (by simp)).hasFDerivAt.fst
  have eq := DFunLike.congr_fun ((hh.congr_of_eventuallyEq he.symm).unique hi) (v,0)
  simpa using! eq

end BerryTabor.Canonical

