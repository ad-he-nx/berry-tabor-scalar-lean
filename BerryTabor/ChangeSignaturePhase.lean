module

public import BerryTabor.ChangeSignatureComparison
public import BerryTabor.TransverseExact

@[expose] public section


/-!
# Nonlinear transition factor

The two leaf signatures give a ratio satisfying the cocycle identity,
including at singular configuration projections. A common gauge cancels
from every overlap. The calibration to the lifted winding is separate.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open Filter Topology Stationary Real
open scoped RealInnerProductSpace ContDiff ComplexConjugate

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def phaseAt (q p : V × V → V) (t : ℝ) (a : V × V) :=
  Circle.exp (π/4 * projectionIndex q p t a)

def corrected (U : Circle) (q p : V × V → V) (t : ℝ) (a : V × V) :=
  U * phaseAt q p t a

variable {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {F : V → V}

theorem ratio (U : Circle) :
    corrected U q p t a * (corrected U Q P s a)⁻¹ =
      Circle.exp (π/4 * (projectionIndex q p t a - projectionIndex Q P s a)) := by
  rw [corrected,corrected,phaseAt,phaseAt,mul_sub,Circle.exp_sub]
  rw [mul_inv,mul_mul_mul_comm,mul_inv_cancel,one_mul]
  exact (div_eq_mul_inv _ _).symm

variable [FiniteDimensional ℝ V] {d : ℕ}
    (G : Generator q p a t) (H : Generator Q P a s)
    (e : E (d+d) ≃L[ℝ] (V × V))

theorem chart_factor (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    {g : E (d+d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : g =ᶠ[𝓝 0] fun y => recentered G H F e (0,y)) (c : Morse.Chart g)
    (U : Circle) {h : ℝ} (hh : 0 < h) :
    prefactor (width c.q h) = (h:ℂ)^d *
      ((corrected U q p t a : ℂ) * conj (corrected U Q P s a : ℂ)) := by
  rw [Maslov.fresnel c.q c.signs hh,chart_comparison G H e hf hs hg he c,
    ← Circle.coe_inv_eq_conj,← Circle.coe_mul,ratio]

theorem cancellation (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    {g : E (d+d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : g =ᶠ[𝓝 0] fun y => recentered G H F e (0,y)) (c : Morse.Chart g)
    (U : Circle) {h : ℝ} (hh : 0 < h) :
    conj (corrected U q p t a : ℂ) * (corrected U Q P s a : ℂ) *
      prefactor (width c.q h) = (h:ℂ)^d := by
  rw [chart_factor G H e hf hs hg he c U hh, ← Circle.coe_inv_eq_conj,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.coe_mul,
    mul_left_comm, ← Circle.coe_mul]
  have hi (u v : Circle) : (u⁻¹*v)*(u*v⁻¹) = 1 := by
    calc
      _ = (u⁻¹*u)*(v*v⁻¹) := by ac_rfl
      _ = 1 := by simp
  rw [hi,Circle.coe_one,mul_one]

theorem joint_cancellation (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S)
    {g : (V × V) × E (d+d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : g =ᶠ[𝓝 0] recentered G H F e)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : Morse.Joint (fun x : ((V × V) × Z) × E (d+d) => g (x.1.1,x.2)))
    (U : Circle) {h : ℝ} (hh : 0 < h) :
    conj (corrected U q p t a : ℂ) * (corrected U Q P s a : ℂ) *
      prefactor (width c.q h) = (h:ℂ)^d := by
  exact cancellation G H e hf hs (Morse.smooth_slice hg 0)
    (germ_slice G H F e he).self_of_nhds (c.chart c.base_zero) U hh

end BerryTabor.Canonical.Transport.Inertia
