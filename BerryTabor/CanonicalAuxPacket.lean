module

public import BerryTabor.CanonicalAux
public import BerryTabor.CanonicalEmission

@[expose] public section


/-! # Identifying the parameterized kernel with the regular phase integral -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

open Critical (axis gradient Base Param)
open Bilinear (split)
open Real (pi)


def reorder (a : Input m → ℂ) (u : Param (m+m) m) := a (u.1,rearrange u.2)
def recover (a : Param (m+m) m → ℂ) (u : Input m) := a (u.1,restore u.2)

theorem reorder_smooth {a : Input m → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : Critical.Smooth univ (reorder a) := by
  refine ⟨?_,(restore ∘ Prod.snd) '' tsupport a,subset_univ _,
    hc.image (by unfold restore; fun_prop),?_⟩
  · apply ha.comp
    unfold rearrange
    fun_prop
  · rintro ⟨h,r⟩ hr
    exact image_eq_zero_of_notMem_tsupport (f := a) (x := (h,rearrange r)) fun hx =>
      hr ⟨(h,rearrange r),hx,restore_rearrange r⟩

theorem recover_smooth {a : Param (m+m) m → ℂ} (ha : Critical.Smooth univ a) :
    ContDiff ℝ ∞ (recover a) ∧ ∃ K : Set (Point m), IsCompact K ∧
      ∀ p : Input m, p.2 ∉ K → recover a p = 0 := by
  obtain ⟨K,_,hk,h⟩ := ha.compact
  refine ⟨?_,rearrange '' K,hk.image (by unfold rearrange; fun_prop),?_⟩
  · apply ha.smooth.comp
    unfold restore
    fun_prop
  intro p hp
  exact h _ (fun he => hp ⟨_,he,rearrange_restore _⟩)


theorem phaseIntegral_eq (S : E m × E m → ℝ) (t : ℝ) (a : Param (m+m) m → ℂ)
    (h : ℝ) (x J : E m) :
    Critical.phaseIntegral (exponent S t) a h ((split m).symm (x,J)) =
      state S t (recover a) h J x := by
  apply integral_congr_ae
  filter_upwards with η
  simp only [Critical.slice,Nonstationary.wave,exponent,rearrange,
    ContinuousLinearEquiv.apply_symm_apply,Left.wave,recover,restore,Bilinear.oscillation,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 2
  ring

theorem state_reorder (S : E m × E m → ℝ) (t : ℝ) (a : Input m → ℂ)
    (h : ℝ) (x J : E m) :
    Critical.phaseIntegral (exponent S t) (reorder a) h ((split m).symm (x,J)) =
      state S t a h J x := by
  have he : recover (reorder a) = a := by ext r; simp [recover,reorder,rearrange_restore]
  rw [phaseIntegral_eq,he]

end BerryTabor.Canonical
