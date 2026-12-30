module

public import BerryTabor.ChangeDensityAngular
public import BerryTabor.ChangeSignatureConstant

@[expose] public section


/-!
# Exact cancellation of the two half-densities and the two leaf phases

Each column has its own shear and mixed projection determinant. The
right-hand column also contributes the square root of the configuration
Jacobian when paired in the left-hand coordinates.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff ComplexConjugate
open PhaseBridge (jac)
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a x : E d × E d}
    {F : E d → E d}

def halfFactor (q p : E d × E d → E d) (t : ℝ) (x : E d × E d) : ℝ :=
  (Real.sqrt (t^d * |(jac q p t x).det|))⁻¹

def densityFactor (q p Q P : E d × E d → E d) (F : E d → E d) (s t : ℝ)
    (x : E d × E d) :=
  Real.sqrt |(fderiv ℝ F (q x)).det| * halfFactor q p t x * halfFactor Q P s x

theorem scalar_factors {m v A B : ℝ} (hm : 0 < m) (hv : 0 < v) (ha : 0 ≤ A)
    (he : m^2*v = A*B) :
    m * (Real.sqrt v * (Real.sqrt A)⁻¹ * (Real.sqrt B)⁻¹) = 1 := by
  have hh : m * Real.sqrt v = Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul ha,← he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm.le]
  have hi : Real.sqrt A * Real.sqrt B ≠ 0 := by rw [← hh]; positivity
  rw [← mul_assoc,← mul_assoc,hh,mul_assoc,← mul_inv,mul_inv_cancel₀ hi]

theorem density_cancels {m : ℝ} (_hs : 0 < s) (ht : 0 < t)
    (h : leadingMagnitude q p Q P F s t x m)
    (hi : Function.Injective (fderiv ℝ F (q x))) :
    m * densityFactor q p Q P F s t x = 1 := by
  have hn : (fderiv ℝ F (q x)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det (fderiv ℝ F (q x)).toLinearMap).mp
      ((Module.End.isUnit_iff _).mpr ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩))
  apply scalar_factors h.1 (abs_pos.mpr hn) (by positivity)
  rw [h.2,mul_pow]
  ring

theorem phase_cancels (U : Circle) :
    (signatureFactor q p Q P s t x : ℂ) *
      (conj (Inertia.corrected U q p t x : ℂ) * (Inertia.corrected U Q P s x : ℂ)) = 1 := by
  rw [signatureFactor,← Inertia.ratio U,← Circle.coe_inv_eq_conj,← Circle.coe_mul,
    ← Circle.coe_mul,mul_mul_mul_comm,mul_inv_cancel,inv_mul_cancel,one_mul,Circle.coe_one]

def normalizedValue (q p Q P : E d × E d → E d) (F : E d → E d)
    (s t : ℝ) (x : E d × E d) (U : Circle) (w : ℂ) :=
  (conj (Inertia.corrected U q p t x : ℂ) * (Inertia.corrected U Q P s x : ℂ)) *
    (densityFactor q p Q P F s t x • w)

theorem normalized_cancels {m : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : leadingMagnitude q p Q P F s t x m)
    (hi : Function.Injective (fderiv ℝ F (q x))) (U : Circle) (w : ℂ) :
    (signatureFactor q p Q P s t x : ℂ) *
      (m • normalizedValue q p Q P F s t x U w) = w := by
  rw [normalizedValue,← mul_smul_comm,smul_smul,density_cancels hs ht h hi,one_smul,
    ← mul_assoc,phase_cancels,one_mul]

end BerryTabor.Canonical.Transport
