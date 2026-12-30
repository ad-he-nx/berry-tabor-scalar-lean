module

public import BerryTabor.MaslovRelative
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section


/-!
# Comparing signed squares with the characteristic polynomial

Use the positive index of a real quadratic form to compare its signed
Morse coordinates with a diagonalization of the geometric Hessian.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Set QuadraticMap
open scoped Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inertia_count (q : ι → ℝ) :
    ∑ i, inertia (q i) = 2 * ({i | 0 < q i}.ncard : ℝ) - Fintype.card ι := by
  have he (a : ℝ) : inertia a = 2 * (if 0 < a then 1 else 0) - 1 := by
    unfold inertia
    split <;> norm_num
  have hs : {i | 0 < q i} = (↑(Finset.univ.filter fun i => 0 < q i) : Set ι) := by
    ext; simp
  simp only [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    hs, Set.ncard_coe_finset, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem inertia_compare (q : ι → ℝ) (r : κ → ℝ) (F : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (hcard : Fintype.card ι = Fintype.card κ) (hi : Function.Injective F)
    (he : ∀ x, ∑ i, q i * x i ^ 2 = ∑ j, r j * (F x j) ^ 2) :
    ∑ i, inertia (q i) = ∑ j, inertia (r j) := by
  have hd : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (κ → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, hcard]
  let e := LinearEquiv.ofBijective F
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  have hg : Equivalent (weightedSumSquares ℝ q) (weightedSumSquares ℝ r) := by
    refine ⟨⟨e,fun x => ?_⟩⟩
    simp only [weightedSumSquares_apply, smul_eq_mul, ← _root_.sq]
    exact (he x).symm
  have hp := hg.sigPos_eq
  rw [QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigPos_weightedSumSquares] at hp
  rw [inertia_count, inertia_count, hcard, hp]

variable [DecidableEq ι] {H : Matrix ι ι ℝ}

theorem spectral_signature (h : H.IsHermitian) :
    signature H = ∑ i, inertia (h.eigenvalues i) := by
  rw [signature, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

def eigenRows (h : H.IsHermitian) : Matrix ι ι ℝ :=
  (h.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

theorem eigenRows_injective (h : H.IsHermitian) :
    Function.Injective (eigenRows h).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rw [eigenRows, det_transpose]
  exact Matrix.det_ne_zero_of_left_inverse (Unitary.coe_star_mul_self h.eigenvectorUnitary)

theorem eigenRows_sum (h : H.IsHermitian) (x : ι → ℝ) :
    (H *ᵥ x) ⬝ᵥ x = ∑ i, h.eigenvalues i * ((eigenRows h *ᵥ x) i)^2 := by
  have hh : H = (eigenRows h)ᵀ * diagonal h.eigenvalues * eigenRows h := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [eigenRows, transpose_transpose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  calc
    _ = (((eigenRows h)ᵀ * diagonal h.eigenvalues * eigenRows h) *ᵥ x) ⬝ᵥ x :=
      congrArg (fun M => (M *ᵥ x) ⬝ᵥ x) hh
    _ = _ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm,
        dotProduct_mulVec x, vecMul_transpose]
      simp only [dotProduct, mulVec_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      ring

end BerryTabor.Canonical.Maslov
