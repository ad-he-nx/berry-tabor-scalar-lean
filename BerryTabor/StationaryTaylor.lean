module

public import BerryTabor.StationaryFlow

@[expose] public section


/-! # The finite local expansion and its Taylor differential identity -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


variable (q : Fin m → ℝ) (a : Amp m)

def jet (j : ℕ) : ℂ := ((lap q)^j) a 0 / j.factorial

def series (k : ℕ) (h : ℝ) : ℂ :=
  ∑ j ∈ Finset.range k, (h:ℂ)^j * jet q a j

@[simp] theorem jet_zero : jet q a 0 = a 0 := by simp [jet]

theorem series_zero (k : ℕ) : series q a (k+1) 0 = a 0 := by
  rw [series, Finset.sum_range_succ']
  simp

theorem term_deriv (j : ℕ) (h : ℝ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^(j+1) * jet q a (j+1))
      ((h:ℂ)^j * jet q (lap q a) j) h := by
  have hd : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 h := Complex.ofRealCLM.hasDerivAt
  have he := (hd.pow (j+1)).mul_const (jet q a (j+1))
  convert! he using 1
  simp only [jet,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ (lap q),
    mul_apply_eq_comp,Nat.add_sub_cancel]
  have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

theorem series_deriv (k : ℕ) (h : ℝ) :
    HasDerivAt (series q a (k+1)) (series q (lap q a) k h) h := by
  have he : series q a (k+1) =
      fun t : ℝ => (∑ j ∈ Finset.range k, (t:ℂ)^(j+1) * jet q a (j+1)) + a 0 := by
    funext t
    rw [series,Finset.sum_range_succ']
    simp
  rw [he]
  apply HasDerivAt.add_const
  exact HasDerivAt.fun_sum fun j _ => term_deriv q a j h

end BerryTabor.Stationary
