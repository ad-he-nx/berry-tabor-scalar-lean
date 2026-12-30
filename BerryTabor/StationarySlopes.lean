module

public import BerryTabor.StationaryParameter
public import BerryTabor.BilinearZero

@[expose] public section


/-! # Smooth divided differences for a family of compact amplitudes -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff

variable {m : ℕ} (q : Fin m → ℝ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Family (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (m : ℕ) where
  a : P × E m → ℂ
  smooth : ContDiff ℝ ∞ a
  K : Set (E m)
  compact : IsCompact K
  support : ∀ p x, x ∉ K → a (p,x) = 0

namespace Family
open Morse

variable (A : Family P m)

theorem compact_slice (p : P) : HasCompactSupport (slice A.a p) :=
  HasCompactSupport.of_support_subset_isCompact A.compact fun x hx =>
    by_contra (fun he => hx (A.support p x he))

def bundle (p : P) : Amp m :=
  (A.compact_slice p).toSchwartzMap (smooth_slice A.smooth p)

theorem continuous : Continuous A.bundle := by
  apply schwartz_continuous A.bundle (slice_family A.smooth).joint A.compact
  intro p
  apply closure_minimal _ A.compact.isClosed
  exact fun x hx => by_contra (fun he => hx (A.support p x he))
  
def shift (p : P) (r : E m × P) := A.a (p + r.2,r.1)

theorem shift_smooth (p : P) : ContDiff ℝ ∞ (A.shift p) :=
  A.smooth.comp ((contDiff_const.add contDiff_snd).prodMk contDiff_fst)


theorem inactive (p : P) {x : E m} (hx : x ∉ A.K) (v : P) :
    fderiv ℝ (A.shift p) (x,v) = 0 := by
  have he : A.shift p =ᶠ[𝓝 (x,v)] 0 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (A.compact.isClosed.isOpen_compl.mem_nhds hx)] with y hy
    exact A.support _ _ hy
  rw [he.fderiv_eq]
  simp

variable [FiniteDimensional ℝ P]

def diff (p : P) (v : P) : Family P m where
  a y := Hadamard.quotient (A.shift p) (y.2,y.1-p) v
  smooth := ((Hadamard.quotient_smooth (A.shift_smooth p)).comp
    (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const))).clm_apply contDiff_const
  K := A.K
  compact := A.compact
  support r x hx := by
    simp [Hadamard.quotient,Hadamard.average,Hadamard.fiber,A.inactive p hx]

theorem diff_self (p v : P) (x : E m) :
    (A.diff p v).bundle p x = fderiv ℝ A.a (p,x) (v,0) := by
  change Hadamard.quotient (A.shift p) (x,p-p) v = _
  rw [sub_self]
  simp only [Hadamard.quotient,Hadamard.average,Hadamard.fiber,smul_zero,
    setIntegral_const,Measure.real,Real.volume_Ioc]
  simp only [sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]

  let L : E m × P → P × E m := fun y => (p+y.2,y.1)
  have he := ((A.smooth.differentiable (by simp)) (L (x,0))).hasFDerivAt.comp (x,0)
    ((hasFDerivAt_snd.const_add p).prodMk hasFDerivAt_fst)
  rw [show fderiv ℝ (A.shift p) (x,0) = _ from he.fderiv]
  simp [L]

def variation (v : P) : Family P m where
  a y := fderiv ℝ A.a y (v,0)
  smooth := (A.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  K := A.K
  compact := A.compact
  support p x hx := by
    rw [← A.diff_self]
    exact (A.diff p v).support p x hx

theorem self (p v : P) : (A.diff p v).bundle p = (A.variation v).bundle p := by
  ext x
  exact A.diff_self p v x

end Family
end BerryTabor.Stationary

