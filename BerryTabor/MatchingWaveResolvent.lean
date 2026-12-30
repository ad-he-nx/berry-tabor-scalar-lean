module

public import BerryTabor.MatchingWaveCompact

@[expose] public section


/-!
# Compact resolvent for arbitrary bounded perturbations

Shift by a real constant so the inverse of the shifted diagonal has
small norm. A Neumann inverse then gives a compact two-sided resolvent
of the perturbed operator, without any truncation in the angle variable.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : H →ₗ.[ℂ] H} {c : ℝ} {K : H →L[ℂ] H}

structure Inverts (P : H →ₗ.[ℂ] H) (c : ℝ) (K : H →L[ℂ] H) : Prop where
  right : ∀ x, ∃ hx : K x ∈ P.domain, P ⟨K x,hx⟩ + (c : ℂ) • K x = x
  left : ∀ y : P.domain, K (P y + (c : ℂ) • (y : H)) = (y : H)
  compact : IsCompactOperator K
  symmetric : K.IsSymmetric

theorem inverts_of_right (hp : IsSelfAdjoint P) (hk : IsCompactOperator K)
    (hr : ∀ x, ∃ hx : K x ∈ P.domain, P ⟨K x,hx⟩ + (c : ℂ) • K x = x) :
    Inverts P c K := by
  have hsym : P.IsFormalAdjoint P := by
    have h := LinearPMap.adjoint_isFormalAdjoint hp.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hp] at h
  have hw (x : H) (y : P.domain) :
      inner ℂ (K x) (P y + (c : ℂ) • (y : H)) = inner ℂ x (y : H) := by
    obtain ⟨hx,he⟩ := hr x
    conv_rhs => rw [← he]
    rw [inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,Complex.conj_ofReal]
    exact congrArg (· + _) (hsym ⟨_,hx⟩ y).symm
  have hsa : K.IsSymmetric := by
    intro x y
    obtain ⟨hy,he⟩ := hr y
    have h := hw x ⟨K y,hy⟩
    rw [he] at h
    exact h
  refine ⟨hr,?_,hk,hsa⟩
  intro y
  apply ext_inner_left ℂ
  intro x
  erw [← hsa x _,hw]

omit [CompleteSpace H] in
theorem Inverts.injective (h : Inverts P c K) : Function.Injective K := by
  intro x y hxy
  obtain ⟨hx,he⟩ := h.right x
  obtain ⟨hy,hf⟩ := h.right y
  have hh : (⟨K x,hx⟩ : P.domain) = ⟨K y,hy⟩ := Subtype.ext hxy
  rw [← he,← hf,hh,hxy]

variable (b : HilbertBasis κ ℂ H) {a : κ → ℝ} {B : H →L[ℂ] H}

theorem compact_resolvent (ha : ∀ R : ℝ, {i | a i ≤ R}.Finite) (hB : IsSelfAdjoint B) :
    ∃ (c : ℝ) (K : H →L[ℂ] H), Inverts (perturbed b a B) c K := by
  obtain ⟨m,hm⟩ := lower_bound ha
  let r := ‖B‖ + 1
  let c := r - m
  have hr : 0 < r := by unfold r; positivity
  have hc (i) : r ≤ a i + c := by unfold c; linarith [hm i]
  obtain ⟨L,hk,hl,he⟩ := diagonal_inverse b ha hr hc
  have hs : ‖-(B * L)‖ < 1 := by
    rw [norm_neg]
    calc
      _ ≤ ‖B‖ * ‖L‖ := norm_mul_le _ _
      _ ≤ ‖B‖ * (1/r) := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
      _ < 1 := by
        rw [← mul_div_assoc,mul_one,div_lt_iff₀ hr]
        unfold r
        linarith
  let M := 1 + B * L
  have hu : IsUnit M := by simpa [M] using isUnit_one_sub_of_norm_lt_one hs
  refine ⟨c,L * Ring.inverse M,inverts_of_right (perturbed_selfAdjoint b a hB)
    (hk.comp_clm (Ring.inverse M)) ?_⟩
  intro x
  let y := Ring.inverse M x
  obtain ⟨hy,hf⟩ := he y
  have hid : y + B (L y) = x := DFunLike.congr_fun (Ring.mul_inverse_cancel M hu) x
  refine ⟨hy,?_⟩
  change B (L y) + multiplier b a ⟨L y,hy⟩ + (c : ℂ) • L y = x
  rw [add_assoc,hf,add_comm,hid]

end BerryTabor.Toroidal
