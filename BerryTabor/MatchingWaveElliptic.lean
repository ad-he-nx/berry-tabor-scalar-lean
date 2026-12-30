module

public import BerryTabor.MatchingDiagonal
public import BerryTabor.MatchingWaveSpectrum

@[expose] public section


/-!
# Unbounded elliptic principal part and bounded corrections

The diagonal levels are unrestricted. A bounded self-adjoint operator
acts on the same Hilbert space, and the sum uses exactly the maximal
domain of the diagonal multiplier. Equality of eigenspaces in a window
is proved coefficient by coefficient, even across arbitrary degeneracies.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis κ ℂ H) (a f : κ → ℝ) {B T : H →L[ℂ] H} {c t : ℝ}

/-- The full operator, without any energy cutoff. -/
def perturbed (B : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  B.toLinearMap +ᵥ multiplier b a

@[simp] theorem perturbed_domain :
    (perturbed b a B).domain = (multiplier b a).domain := rfl

theorem perturbed_apply (x : (perturbed b a B).domain) :
    perturbed b a B x = B x + multiplier b a x := rfl

theorem perturbed_basis (k : κ) :
    perturbed b a B ⟨b k, multiplier_dom b a k⟩ = (a k : ℂ) • b k + B (b k) := by
  erw [perturbed_apply,multiplier_eigen,add_comm]

theorem perturbed_mem (x : H) :
    x ∈ eigenspace (perturbed b a B) t ↔
      ∀ k, ((t - a k : ℝ) : ℂ) * inner ℂ (b k) x = inner ℂ (b k) (B x) := by
  constructor
  · rintro ⟨hx,he⟩ k
    have hh := congrArg (inner ℂ (b k)) he
    erw [perturbed_apply,inner_add_right,multiplier_coeff,inner_smul_right] at hh
    rw [Complex.ofReal_sub,sub_mul]
    exact sub_eq_of_eq_add hh.symm
  · intro h
    let y := (t : ℂ) • x - B x
    have hy (k) : inner ℂ (b k) y = (a k : ℂ) * inner ℂ (b k) x := by
      rw [show y = _ from rfl,inner_sub_right,inner_smul_right,← h,Complex.ofReal_sub,sub_mul]
      abel
    have hx : x ∈ (perturbed b a B).domain := ⟨y,hy⟩
    refine ⟨hx,?_⟩
    have he : multiplier b a ⟨x,hx⟩ = y := by
      apply coeff_ext b
      intro k
      rw [multiplier_coeff,hy]
    erw [perturbed_apply,he]
    change B x + ((t : ℂ) • x - B x) = _
    abel

variable [CompleteSpace H]

/-- Testing the adjoint on all single modes forces its domain to lie in
the original maximal domain, including when the levels are unbounded. -/
theorem perturbed_selfAdjoint (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (perturbed b a B) := by
  let P := perturbed b a B
  have hd : Dense (P.domain : Set H) := multiplier_dense b a
  have hs : P.IsFormalAdjoint P := by
    intro x y
    rw [perturbed_apply,perturbed_apply,inner_add_left,inner_add_right]
    exact congrArg₂ (· + ·) (hB.isSymmetric _ _) (multiplier_symmetric b a x y)
  have hf : P.IsFormalAdjoint P.adjoint := (LinearPMap.adjoint_isFormalAdjoint hd).symm
  have hc (x : P.adjoint.domain) (k : κ) :
      inner ℂ (b k) (P.adjoint x - B x) = (a k : ℂ) * inner ℂ (b k) (x : H) := by
    have h := hf ⟨b k,multiplier_dom b a k⟩ x
    change inner ℂ (perturbed b a B _) _ = inner ℂ (b k) _ at h
    rw [perturbed_basis,inner_add_left,inner_smul_left,Complex.conj_ofReal] at h
    rw [inner_sub_right,← h]
    erw [hB.isSymmetric (b k) (x : H),add_sub_cancel_right]
  apply LinearPMap.isSelfAdjoint_def.mpr
  have hle := hs.le_adjoint hd
  apply le_antisymm _ hle
  refine ⟨fun x hx => ⟨P.adjoint ⟨x,hx⟩ - B x,hc _⟩,?_⟩
  intro x y hxy
  exact (hle.2 hxy.symm).symm

theorem bounded_mem (hB : IsSelfAdjoint B) (hT : IsSelfAdjoint T)
    (he : ∀ k, T (b k) = (f k : ℂ) • b k + B (b k)) (x : H) :
    x ∈ eigenspace (T.toPMap ⊤) t ↔
      ∀ k, ((t - f k : ℝ) : ℂ) * inner ℂ (b k) x = inner ℂ (b k) (B x) := by
  have hc (k) : inner ℂ (b k) (T x) = (f k : ℂ) * inner ℂ (b k) x + inner ℂ (b k) (B x) := by
    erw [← hT.isSymmetric (b k) x,he,inner_add_left,inner_smul_left,Complex.conj_ofReal,
      hB.isSymmetric (b k) x]
    rfl
  constructor
  · rintro ⟨_,hx⟩ k
    change T x = _ at hx
    have hh := hc k
    rw [hx,inner_smul_right,add_comm] at hh
    rw [Complex.ofReal_sub,sub_mul]
    exact sub_eq_of_eq_add hh
  · intro h
    refine ⟨Submodule.mem_top,?_⟩
    change T x = _
    apply coeff_ext b
    intro k
    rw [hc,inner_smul_right,← h,Complex.ofReal_sub,sub_mul]
    abel

/-- Only the coordinates on which the perturbation acts or either
diagonal could enter the observed energy need to agree. -/
theorem perturbed_eigenspace (hB : IsSelfAdjoint B) (hT : IsSelfAdjoint T)
    (he : ∀ k, T (b k) = (f k : ℂ) • b k + B (b k))
    (ho : ∀ k, f k = a k - c ∨ (a k ≠ t ∧ f k ≠ t-c ∧ B (b k) = 0)) :
    eigenspace (perturbed b a B) t = eigenspace (T.toPMap ⊤) (t-c) := by
  ext x
  rw [perturbed_mem,bounded_mem b f hB hT he]
  apply forall_congr'
  intro k
  rcases ho k with hk | ⟨ha,hf,hz⟩
  · rw [hk,sub_sub_sub_cancel_right]
  have hc : inner ℂ (b k) (B x) = 0 := by
    erw [← hB.isSymmetric (b k) x,hz,inner_zero_left]
  simp only [hc,mul_eq_zero,Complex.ofReal_eq_zero,sub_ne_zero.mpr ha.symm,
    sub_ne_zero.mpr hf.symm,false_or]

end BerryTabor.Toroidal
