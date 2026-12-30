module

public import BerryTabor.CanonicalVectors

@[expose] public section


/-! # Exact normalization of the physical matrix element -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box (Label)



variable (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hc : ContDiff ℝ ∞ c) (kc : HasCompactSupport c)


def columnScale (m : ℕ) (t h : ℝ) : ℂ := ((Real.sqrt ((t*h)^m))⁻¹ : ℝ)

def vector (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (t h : ℝ) (J : E m) : PhysicalSpace m :=
  columnScale m t h • rawVector hs ha ka t h J

theorem columnScale_eq (m : ℕ) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    conj (columnScale m t h) * columnScale m t h * ((t:ℂ)*h)^m = 1 := by
  have hp := pow_pos (mul_pos ht hh) m
  rw [columnScale,Complex.conj_ofReal,← sq]
  exact_mod_cast (show ((Real.sqrt ((t*h)^m))⁻¹)^2 * (t*h)^m = 1 by
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne'])

theorem normalized_inner {h : ℝ} (ht : 0 < t) (hh : 0 < h) (I J : E m) {b : ℂ}
    (he : pairing S t a c h I J = ((t:ℂ)*h)^m * b) :
    inner ℂ (vector hs ha ka t h I) (vector hs hc kc t h J) = b := by
  rw [vector,vector,inner_smul_left,inner_smul_right,raw_inner,he,← mul_assoc,← mul_assoc,
    columnScale_eq _ ht hh,one_mul]

end BerryTabor.Canonical
