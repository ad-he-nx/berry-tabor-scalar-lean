module

public import BerryTabor.MatchingWaveRelativeSpectral
public import BerryTabor.MatchingWaveDecay

@[expose] public section


/-!
# Expressing a bounded correction in relative form
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {b : HilbertBasis κ ℂ H} {q : κ → ℝ} {c : ℝ} {L B C : H →L[ℂ] H}

structure WeightInverse (b : HilbertBasis κ ℂ H) (q : κ → ℝ) (c : ℝ) (L : H →L[ℂ] H) : Prop where
  bound : ‖L‖ ≤ 1
  left : ∀ x : (multiplier b q).domain, L (weighted b q c x) = (x : H)

theorem weightInverse [CompleteSpace H] (b : HilbertBasis κ ℂ H)
    (ha : ∀ R : ℝ, {i | q i ≤ R}.Finite) (hc : ∀ i, 1 ≤ q i + c) :
    ∃ L, WeightInverse b q c L := by
  obtain ⟨L,_,hl,h⟩ := diagonal_inverse b ha zero_lt_one hc
  refine ⟨L,by simpa using hl,?_⟩
  intro x
  obtain ⟨hy,he⟩ := h (weighted b q c x)
  let y : (multiplier b q).domain := ⟨L (weighted b q c x),hy⟩
  have he' : weighted b q c y = weighted b q c x := he
  have hn := weighted_dominates hc (y-x)
  rw [map_sub,he',sub_self,norm_zero,Submodule.coe_sub] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

theorem WeightInverse.basis (hl : WeightInverse b q c L) (i : κ) :
    ((q i+c : ℝ) : ℂ) • L (b i) = b i := by
  rw [← map_smul,← weighted_basis,hl.left]

theorem WeightInverse.norm (hl : WeightInverse b q c L) (B : H →L[ℂ] H) :
    ‖B*L‖ ≤ ‖B‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hl.bound)

theorem WeightInverse.propagates (hl : WeightInverse b q c L) (hc : ∀ i, 1 ≤ q i+c)
    {s t : Finset κ} (hp : Propagates b s t B) : Propagates b s t (B*L) := by
  intro i hi j hj
  have hn : ((q i+c : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hc i)).ne'
  apply mul_left_cancel₀ hn
  change _ * inner ℂ _ (B (L (b i))) = _
  rw [← inner_smul_right,← map_smul,hl.basis,hp i hi j hj,mul_zero]

theorem WeightInverse.perturbed (hl : WeightInverse b q c L) (B : H →L[ℂ] H) :
    relativeSum b q c (B*L) = Toroidal.perturbed b q B := by
  have he (x : (multiplier b q).domain) :
      relativeSum b q c (B*L) x = Toroidal.perturbed b q B x := by
    change multiplier b q x + B (L (weighted b q c x)) = B x + multiplier b q x
    rw [hl.left,add_comm]
  apply le_antisymm
  · exact ⟨le_rfl,fun x y hxy => (he x).trans (congrArg (Toroidal.perturbed b q B).toFun
      (Subtype.ext hxy))⟩
  exact ⟨le_rfl,fun x y hxy => (he x).symm.trans (congrArg (relativeSum b q c (B*L)).toFun
    (Subtype.ext hxy))⟩

theorem WeightInverse.vadd (hl : WeightInverse b q c L) (B C : H →L[ℂ] H) :
    relativeSum b q c (B + C*L) = C.toLinearMap +ᵥ relativeSum b q c B := by
  have he (x : (multiplier b q).domain) :
      relativeSum b q c (B + C*L) x = (C.toLinearMap +ᵥ relativeSum b q c B) x := by
    change multiplier b q x + (B (weighted b q c x) + C (L (weighted b q c x))) =
      C x + (multiplier b q x + B (weighted b q c x))
    rw [hl.left]
    abel
  apply le_antisymm
  · exact ⟨le_rfl,fun x y hxy => (he x).trans (congrArg (C.toLinearMap +ᵥ relativeSum b q c B).toFun
      (Subtype.ext hxy))⟩
  exact ⟨le_rfl,fun x y hxy => (he x).symm.trans (congrArg (relativeSum b q c (B+C*L)).toFun
    (Subtype.ext hxy))⟩

theorem Balanced.vadd [CompleteSpace H] (hb : Balanced b q c B)
    (hl : WeightInverse b q c L) (hs : IsSelfAdjoint C) :
    Balanced b q c (B + C*L) := by
  intro i j
  change _ * inner ℂ (b i) (B (b j) + C (L (b j))) =
    _ * inner ℂ (B (b i) + C (L (b i))) (b j)
  rw [inner_add_right,inner_add_left,mul_add,mul_add,hb]
  congr 1
  rw [← inner_smul_right,← map_smul,hl.basis]
  conv_rhs => lhs; rw [← Complex.conj_ofReal]
  rw [← inner_smul_left,← map_smul,hl.basis]
  exact (hs.isSymmetric (b i) (b j)).symm

end BerryTabor.Toroidal
