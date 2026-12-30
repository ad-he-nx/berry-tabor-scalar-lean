module

public import BerryTabor.MaslovHessian
public import BerryTabor.MaslovAtlasTransport
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


/-!
# The relative signature and half-density in a regular change of shear

For the Hessian H of the free-shear transition the identities are
    (s-t) H (A+tB) = A+sB,
    Δσ = signature(H) - d sign(s-t).
Together these determine the phase and the modulus of the principal
stationary factor. We compute both from the actual angular tangent frame.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {t s : ℝ} {u : ι → ℝ}

theorem hessian_factor (ht : (A+t • B).det ≠ 0) (hne : s-t ≠ 0) :
    (s-t) • (shearHessian A B t s * (A+t • B)) = A+s • B := by
  rw [shearHessian, slope, add_mul, Matrix.smul_mul, one_mul,
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr ht),
    smul_add, smul_inv_smul₀ hne, sub_smul]
  abel

theorem hessian_jacobian (ht : (A+t • B).det ≠ 0) (hne : s-t ≠ 0) :
    (s-t) ^ Fintype.card ι * ((shearHessian A B t s).det * (A+t • B).det) =
      (A+s • B).det := by
  rw [← det_mul, ← det_smul, hessian_factor ht hne]

theorem hessian_nondegenerate (ht : (A+t • B).det ≠ 0)
    (hs : (A+s • B).det ≠ 0) (hne : s-t ≠ 0) :
    (shearHessian A B t s).det ≠ 0 := by
  rw [← hessian_jacobian ht hne] at hs
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2).1

theorem hessian_symmetric (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0) (s : ℝ) :
    (shearHessian A B t s).IsHermitian :=
  (h.slope_symmetric ht).add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))

/-- The sum is used only on nonsingular real symmetric matrices. Roots
of the characteristic polynomial retain algebraic multiplicities. -/
def signature (H : Matrix ι ι ℝ) := (H.charpoly.roots.map inertia).sum

theorem Normal.hessian_factorization (N : Normal A B t u)
    (ht : (A+t • B).det ≠ 0) (s : ℝ) :
    shearHessian A B t s = N.Q * diagonal (fun i => u i + (s-t)⁻¹) * N.Q⁻¹ := by
  have hd : diagonal (fun i => u i + (s-t)⁻¹) =
      diagonal u + (s-t)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add]
    simp
  rw [shearHessian, N.slope_factor ht, hd, mul_add, add_mul, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr N.left)]

theorem Normal.signature_eq (N : Normal A B t u) (ht : (A+t • B).det ≠ 0) (s : ℝ) :
    signature (shearHessian A B t s) = ∑ i, inertia (u i + (s-t)⁻¹) := by
  have he : (shearHessian A B t s).charpoly.roots =
      Multiset.map (fun i => u i + (s-t)⁻¹) Finset.univ.val := by
    rw [N.hessian_factorization ht, charpoly_mul_comm, ← mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr N.left), one_mul, charpoly_diagonal,
      Polynomial.roots_prod]
    · simp [-map_add, -map_inv₀]
    · simp [-map_add, -map_inv₀, Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [signature, he, Multiset.map_map]
  rfl

/-- The phase does not depend on any chosen diagonalization. -/
def stationaryPhase (A B : Matrix ι ι ℝ) (t s : ℝ) : Circle :=
  Circle.exp (π/4 * (signature (shearHessian A B t s) - Fintype.card ι * inertia (s-t)))

theorem stationary_weight (F : ℝ) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    (hs : (A+s • B).det ≠ 0) (hne : s-t ≠ 0) :
    weight F h hs = weight F h ht * stationaryPhase A B t s := by
  obtain ⟨u, ⟨N⟩⟩ := h.normal ht
  rw [stationaryPhase, N.signature_eq ht]
  exact weight_jump F h ht hs hne N

/-- Magnitude of an angular half-density in the regular projection. -/
def modulus (A B : Matrix ι ι ℝ) (t : ℝ) : ℝ := (√|(A+t • B).det|)⁻¹

/-- Product of the free shear prefactor and the Hessian factor. -/
def stationaryModulus (A B : Matrix ι ι ℝ) (t s : ℝ) :=
  (√(|s-t| ^ Fintype.card ι) * √|(shearHessian A B t s).det|)⁻¹

theorem stationary_modulus (ht : (A+t • B).det ≠ 0) (hne : s-t ≠ 0) :
    modulus A B s = modulus A B t * stationaryModulus A B t s := by
  rw [modulus, modulus, stationaryModulus, ← hessian_jacobian ht hne,
    abs_mul, abs_mul, abs_pow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    ← mul_assoc, _root_.mul_inv_rev]

def principal (F : ℝ) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0) :=
  (modulus A B t : ℂ) * (weight F h ht : ℂ)

theorem principal_transition (F : ℝ) (h : Lagrangian A B) (ht : (A+t • B).det ≠ 0)
    (hs : (A+s • B).det ≠ 0) (hne : s-t ≠ 0) :
    principal F h hs =
      principal F h ht * ((stationaryModulus A B t s : ℂ) * (stationaryPhase A B t s : ℂ)) := by
  rw [principal, principal, stationary_modulus ht hne, stationary_weight _ h ht hs hne,
    Complex.ofReal_mul, Circle.coe_mul]
  ring

variable {J X Λ : Type*} [TopologicalSpace X] [AddCommGroup Λ]
    {T : Translations Λ X} {C : Atlas T J ι} {i j : J} {x : X}

/-- Translated overlaps include both the actual Hessian signature and the
angle character. The signature is evaluated in the source local frame. -/
theorem Atlas.signature_transition (f : Lift T C.gauss) (k : Λ)
    (hi : x ∈ C.regular i t) (hj : T.shift k x ∈ C.regular j s) (hne : s-t ≠ 0) :
    Atlas.value f hj =
      Atlas.value f hi * stationaryPhase (C.A i x) (C.B i x) t s * f.holonomy k := by
  have hs := Atlas.pullback_regular k hi.1 hj
  rw [Atlas.transferred f k hs hj]
  exact congrArg (· * f.holonomy k) (stationary_weight (f.arg x)
    (C.lagrangian i x hi.1) hi.2 hs.2 hne)

end BerryTabor.Canonical.Maslov
