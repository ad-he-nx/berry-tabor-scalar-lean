module

public import BerryTabor.StationaryProfile
public import BerryTabor.StationaryFourierSlope

@[expose] public section


/-! # Taylor polynomials of Fourier integrals along parameter lines -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]

namespace Profile
variable (A : Profile P m) (p d : P) (w : E m)

def val (h : ℝ) := 𝓕 (A.bundle (p+h • d,d)) w

theorem derivative (h : ℝ) : HasDerivAt (A.val p d w) (A.step.val p d w h) h := by
  have he := A.fourier_deriv w (p,d) (d,0) h
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] at he
  exact he

def iter (A : Profile P m) : ℕ → Profile P m
  | 0 => A
  | j+1 => iter A.step j

def coeff (j : ℕ) := (A.iter j).val p d w 0 / j.factorial

def series (k : ℕ) (h : ℝ) :=
  ∑ j ∈ Finset.range k, (h:ℂ)^j * A.coeff p d w j

@[simp] theorem coeff_zero : A.coeff p d w 0 = A.val p d w 0 := by simp [coeff,iter]

theorem series_zero (k : ℕ) : A.series p d w (k+1) 0 = A.val p d w 0 := by
  rw [series,Finset.sum_range_succ']
  simp

theorem term_deriv (j : ℕ) (h : ℝ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^(j+1) * A.coeff p d w (j+1))
      ((h:ℂ)^j * A.step.coeff p d w j) h := by
  have hd : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 h := Complex.ofRealCLM.hasDerivAt
  have he := (hd.pow (j+1)).mul_const (A.coeff p d w (j+1))
  convert! he using 1
  simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,iter,
    Nat.add_sub_cancel]
  have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

theorem series_deriv (k : ℕ) (h : ℝ) :
    HasDerivAt (A.series p d w (k+1)) (A.step.series p d w k h) h := by
  have he : A.series p d w (k+1) =
      fun t : ℝ => (∑ j ∈ Finset.range k, (t:ℂ)^(j+1) * A.coeff p d w (j+1)) + A.val p d w 0 := by
    funext t
    rw [series,Finset.sum_range_succ']
    simp
  rw [he]
  apply HasDerivAt.add_const
  exact HasDerivAt.fun_sum fun j _ => A.term_deriv p d w j h

end Profile
end BerryTabor.Stationary
