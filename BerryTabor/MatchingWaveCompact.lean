module

public import BerryTabor.MatchingWaveFinite
public import BerryTabor.MatchingWaveElliptic

@[expose] public section


/-!
# Compact diagonal inverses for proper level maps

An arbitrary Hilbert basis is allowed. Approximation by finite sections
in operator norm uses only finiteness of the sublevels.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis κ ℂ H) {a : κ → ℝ} {M : ℝ} {T : H →L[ℂ] H}

theorem diagonal_bounded (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) :
    ∃ T : H →L[ℂ] H, ∀ x i, inner ℂ (b i) (T x) = (a i : ℂ) * inner ℂ (b i) x := by
  let A := Weighted.op (Equiv.refl κ) hM (a := fun i => (a i : ℂ))
    (fun i => by rw [Complex.norm_real,Real.norm_eq_abs]; exact ha i)
  refine ⟨b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap),?_⟩
  intro x i
  rw [← b.repr_apply_apply,← b.repr_apply_apply]
  change b.repr (b.repr.symm (A (b.repr x))) i = _
  rw [b.repr.apply_symm_apply]
  rfl

theorem diagonal_bound (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M)
    (ht : ∀ x i, inner ℂ (b i) (T x) = (a i : ℂ) * inner ℂ (b i) x) :
    ‖T‖ ≤ M := by
  apply T.opNorm_le_bound hM
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow]
  refine hasSum_le ?_ (parseval b (T x)) ((parseval b x).mul_left (M ^ 2))
  intro i
  rw [ht, norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hM).mpr (ha i)) (sq_nonneg _)

theorem FiniteRange.compact (ht : FiniteRange T) : IsCompactOperator T := by
  obtain ⟨Y,hY,hy⟩ := ht
  exact (isCompactOperator_of_locallyCompactSpace_rng Y.subtypeL).comp_clm (T.codRestrict Y hy)

variable [CompleteSpace H]

theorem diagonal_compact (ha : ∀ ε : ℝ, 0 < ε → {i | ε ≤ |a i|}.Finite)
    (ht : ∀ x i, inner ℂ (b i) (T x) = (a i : ℂ) * inner ℂ (b i) x) :
    IsCompactOperator T := by
  apply (show IsClosed {U : H →L[ℂ] H | IsCompactOperator U} from
    isClosed_setOfPred_isCompactOperator).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let g (i) := if ε/2 ≤ |a i| then 0 else a i
  have hg (i) : |g i| ≤ ε/2 := by
    unfold g
    split_ifs with h
    · rw [abs_zero]; positivity
    exact (lt_of_not_ge h).le
  obtain ⟨U,hu⟩ := diagonal_bounded b (by positivity) hg
  refine ⟨T-U,?_,?_⟩
  · apply FiniteRange.compact
    apply FiniteRange.of_coords b _ (ha (ε/2) (by positivity))
    intro x i hi
    simp only [mem_ofPred_eq] at hi
    rw [sub_apply,inner_sub_right,ht,hu,show g i = a i from ite_eq_right hi,sub_self]
  rw [dist_eq_norm,sub_sub_cancel]
  exact lt_of_le_of_lt (diagonal_bound b (by positivity) hg hu) (by linarith)

theorem lower_bound (ha : ∀ R : ℝ, {i | a i ≤ R}.Finite) :
    ∃ m : ℝ, ∀ i, m ≤ a i := by
  obtain ⟨m,hm⟩ := ((ha 0).image a).bddBelow
  refine ⟨min m 0,fun i => ?_⟩
  by_cases hi : a i ≤ 0
  · exact (min_le_left _ _).trans (hm ⟨i,hi,rfl⟩)
  exact (min_le_right _ _).trans (le_of_not_ge hi)

theorem diagonal_inverse (ha : ∀ R : ℝ, {i | a i ≤ R}.Finite)
    {r c : ℝ} (hr : 0 < r) (hc : ∀ i, r ≤ a i + c) :
    ∃ L : H →L[ℂ] H, IsCompactOperator L ∧ ‖L‖ ≤ 1/r ∧
      ∀ x, ∃ hx : L x ∈ (multiplier b a).domain,
        multiplier b a ⟨L x,hx⟩ + (c : ℂ) • L x = x := by
  let g (i) := 1 / (a i + c)
  have hg (i) : |g i| ≤ 1/r := by
    have := hr.trans_le (hc i)
    unfold g
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hr (hc i)
  have hfin (ε : ℝ) (hε : 0 < ε) : {i | ε ≤ |g i|}.Finite := by
    refine (ha (1/ε-c)).subset ?_
    intro i hi
    have hp := hr.trans_le (hc i)
    change ε ≤ |1 / (a i + c)| at hi
    rw [abs_of_pos (by positivity),le_div_iff₀ hp,mul_comm] at hi
    exact le_sub_iff_add_le.mpr ((le_div_iff₀ hε).mpr hi)
  obtain ⟨L,hl⟩ := diagonal_bounded b (by positivity) hg
  refine ⟨L,diagonal_compact b hfin hl,diagonal_bound b (by positivity) hg hl,fun x => ?_⟩
  let y := x - (c : ℂ) • L x
  have he (i) : inner ℂ (b i) y = (a i : ℂ) * inner ℂ (b i) (L x) := by
    have hne : (a i : ℂ) + c ≠ 0 := by
      exact_mod_cast (hr.trans_le (hc i)).ne'
    rw [show y = _ from rfl,inner_sub_right,inner_smul_right,hl]
    simp only [g,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add]
    field_simp
    ring
  have hx : L x ∈ (multiplier b a).domain := ⟨y,he⟩
  refine ⟨hx,?_⟩
  have he' : multiplier b a ⟨L x,hx⟩ = y := by
    apply coeff_ext b
    intro i
    rw [multiplier_coeff,he]
  rw [he']
  exact sub_add_cancel _ _

end BerryTabor.Toroidal
