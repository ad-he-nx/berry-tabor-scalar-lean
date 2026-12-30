module

public import BerryTabor.StationaryFamily

@[expose] public section


/-!
# Summable majorants for the stationary coefficients

At h = 1 the difference of two successive remainders is exactly
the coefficient added in the second approximation.
-/
namespace BerryTabor.Stationary

theorem Expansion.summable {X W : Type*} (A : Expansion X W) (j : ℕ) :
    ∃ B : W → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧ ∀ x w, ‖A.coeff j x w‖ ≤ B w := by
  obtain ⟨B,hB,hb,he⟩ := A.error j
  obtain ⟨C,hC,hc,hf⟩ := A.error (j+1)
  refine ⟨_,hB.add hC,fun w => add_nonneg (hb w) (hc w),?_⟩
  intro x w
  have h := add_le_add (he 1 zero_lt_one le_rfl x w) (hf 1 zero_lt_one le_rfl x w)
  simp only [Complex.ofReal_one,one_pow,one_mul,mul_one,Finset.sum_range_succ] at h
  have ht := (norm_sub_le _ _).trans h
  rw [← sub_sub,sub_sub_cancel] at ht
  exact ht

end BerryTabor.Stationary
