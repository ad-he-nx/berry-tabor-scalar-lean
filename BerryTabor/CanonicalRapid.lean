module

public import BerryTabor.StationaryProfileFast
public import BerryTabor.StationaryModeWeight
public import BerryTabor.CanonicalRealSymbol
public import BerryTabor.RareFastFourier

@[expose] public section


/-! # Rapid decay and compact support of all the local Weyl coefficients -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

variable {r : E m × E m} {F : Patch q p r t} {W : Window F}

open Toroidal IntegralActions UnitAddTorus
open Rare.Box (Label)

namespace Window.Column
variable (C D : W.Column)

namespace Product
variable {C D}


def base (m : ℕ) : E m →L[ℝ] PairBase m :=
  (0 : E m →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))

theorem fast (R : Product C D) (j : ℕ) :
    PhaseShift.Fast (fun k : lattice m => fun x => R.series.coeff j x ((integerAction m).symm k)) := by
  let T := (Profile.start R.smooth R.compact).iter j
  have hh := Profile.fast_power ((T.fast motion motion_norm).comp (base m)) j
  convert! hh using 1
  funext k x
  simp only [series,angularExpansion,Profile.expansion,Profile.coeff,Profile.val,
    zero_smul,add_zero,Profile.mode,Profile.factor,Equiv.apply_symm_apply]
  rfl

theorem supported (R : Product C D) (j : ℕ) :
    ∃ K : Set (E m), IsCompact K ∧ ∀ x ∉ K, ∀ w, R.series.coeff j x w = 0 := by
  let T := (Profile.start R.smooth R.compact).iter j
  refine ⟨(fun u : PairBase m => u.2.1) '' T.L,T.bound.image continuous_snd.fst,?_⟩
  intro x hx w
  have hn : center x ∉ T.L := fun he => hx ⟨_,he,rfl⟩
  have hz := T.inactive_mode motion (integerAction m w) hn
  rw [Profile.mode,Equiv.symm_apply_apply] at hz
  simp only [series,angularExpansion,Profile.expansion,Profile.coeff,Profile.val,
    zero_smul,add_zero]
  dsimp only [T] at hz
  rw [hz,zero_div,mul_zero]

end Product
end Window.Column
end BerryTabor.Canonical