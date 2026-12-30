module

public import BerryTabor.MaslovAtlas
public import BerryTabor.MaslovSignature
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section


/-!
# Real graph normal form of a Lagrangian frame

Nonsingularity of the sheared configuration derivative A+tB gives
a symmetric graph slope B(A+tB)⁻¹. Its orthogonal diagonalization
gives a joint real normal form of A and B. We derive the eigenvalue
transformation for any second regular projection, including the case
in which the two projections lie on opposite sides of a caustic.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix
open scoped Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {t s : ℝ} {u : ι → ℝ}

def slope (A B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  B * (A + t • B)⁻¹

theorem Lagrangian.slope_symmetric (h : Lagrangian A B)
    (ht : (A + t • B).det ≠ 0) : (slope A B t).IsHermitian := by
  let M := A + t • B
  have he (v w : ι → ℝ) : (M *ᵥ v) ⬝ᵥ (B *ᵥ w) = (B *ᵥ v) ⬝ᵥ (M *ᵥ w) := by
    dsimp only [M]
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      add_dotProduct, dotProduct_add, h.isotropic, smul_dotProduct, dotProduct_smul]
  have hu (v w : ι → ℝ) : v ⬝ᵥ (slope A B t *ᵥ w) = (slope A B t *ᵥ v) ⬝ᵥ w := by
    have hh := he (M⁻¹ *ᵥ v) (M⁻¹ *ᵥ w)
    simp only [mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr ht),
      one_mulVec] at hh
    exact hh
  rw [isHermitian_iff_isSymm]
  ext i j : 2
  have hh := hu (Pi.single j 1) (Pi.single i 1)
  simp only [single_dotProduct, dotProduct_single, mulVec_single_one, one_mul, mul_one] at hh
  exact hh

/-- The basis in configuration space and the frame on the source
are allowed to vary. Only their invertibility is needed below. -/
structure Normal (A B : Matrix ι ι ℝ) (t : ℝ) (u : ι → ℝ) where
  Q : Matrix ι ι ℝ
  R : Matrix ι ι ℝ
  left : Q.det ≠ 0
  right : R.det ≠ 0
  config : A = Q * diagonal (fun i => 1-t*u i) * R
  momentum : B = Q * diagonal u * R

theorem Lagrangian.normal (h : Lagrangian A B) (ht : (A + t • B).det ≠ 0) :
    ∃ u : ι → ℝ, Nonempty (Normal A B t u) := by
  have hk := h.slope_symmetric ht
  let M := A + t • B
  let Q : Matrix ι ι ℝ := hk.eigenvectorUnitary
  let R := star Q * M
  have hq : Q * star Q = 1 := Unitary.coe_mul_star_self hk.eigenvectorUnitary
  have hqr : Q * R = M := by rw [show R = star Q * M from rfl, ← mul_assoc, hq, one_mul]
  have hs : slope A B t = Q * diagonal hk.eigenvalues * star Q := by
    conv_lhs => rw [hk.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hp : B = Q * diagonal hk.eigenvalues * R := by
    rw [show R = star Q * M from rfl, ← mul_assoc, ← hs]
    exact (Matrix.nonsing_inv_mul_cancel_right M B (isUnit_iff_ne_zero.mpr ht)).symm
  have hr : R.det ≠ 0 := by
    intro hz
    exact ht (show M.det = 0 by rw [← hqr, det_mul, hz, mul_zero])
  refine ⟨hk.eigenvalues, ⟨⟨Q, R, Matrix.det_ne_zero_of_right_inverse hq, hr, ?_, hp⟩⟩⟩
  have hdiag : diagonal (fun i => 1-t*hk.eigenvalues i) =
      1 - t • diagonal hk.eigenvalues := by
    rw [← diagonal_smul, ← diagonal_one, diagonal_sub]
    rfl
  rw [hdiag, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, ← hp, hqr]
  exact (add_sub_cancel_right A (t • B)).symm

namespace Normal

theorem projection (N : Normal A B t u) (s : ℝ) :
    A + s • B = N.Q * diagonal (fun i => 1 + (s-t)*u i) * N.R := by
  have hh : diagonal (fun i => 1 + (s-t)*u i) =
      diagonal (fun i => 1-t*u i) + s • diagonal u := by
    rw [← diagonal_smul, diagonal_add]
    congr 1
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hh, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← N.config, ← N.momentum]

theorem regular (N : Normal A B t u) (hs : (A + s • B).det ≠ 0) :
    ∀ i, 1 + (s-t)*u i ≠ 0 := by
  rw [N.projection, det_mul, det_mul, det_diagonal] at hs
  have hn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).1).2
  exact fun i => Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)

theorem shift (N : Normal A B t u) (hs : (A + s • B).det ≠ 0) :
    Nonempty (Normal A B s (shifted t s ∘ u)) := by
  let D := fun i => 1+(s-t)*u i
  have hn : ∀ i, D i ≠ 0 := N.regular hs
  have hd : (diagonal D * N.R).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hn i) N.right
  refine ⟨⟨N.Q, diagonal D * N.R, N.left, hd, ?_, ?_⟩⟩
  · rw [← mul_assoc, mul_assoc N.Q, diagonal_mul_diagonal]
    have he : (fun i => (1 - s * (shifted t s ∘ u) i) * D i) =
        fun i => 1-t*u i := by
      ext i
      change (1 - s * (u i / D i)) * D i = _
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (hn i)]
      dsimp only [D]
      ring
    rw [he]
    exact N.config
  · rw [← mul_assoc, mul_assoc N.Q, diagonal_mul_diagonal]
    have he : (fun i => (shifted t s ∘ u) i * D i) = u :=
      funext fun i => div_mul_cancel₀ (u i) (hn i)
    rw [he]
    exact N.momentum

end Normal
end BerryTabor.Canonical.Maslov
