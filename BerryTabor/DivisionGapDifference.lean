module

public import BerryTabor.DivisionGapTail

@[expose] public section


/-! # The finite gap count is squeezed by two secant slopes -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

theorem length_bounds (s : Finset ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    count s b * (b-a) ≤ length s b - length s a ∧
    length s b - length s a ≤ (count s a + 1) * (b-a) := by
  induction s using Finset.induction_on_min with
  | empty => simp [count,starts,length,hit,sub_nonneg.mpr hab]
  | insert x s hx ih =>
    have hb := ha.trans hab
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      simp [count_single,length_single x ha,length_single x hb,sub_nonneg.mpr hab]
    let y := s.min' h
    have hy : y ∈ s := s.min'_mem h
    have hm : ∀ z ∈ s, y ≤ z := fun _ hz => s.min'_le _ hz
    rw [length_insert hx hy hm ha,length_insert hx hy hm hb,
      count_insert hx hy hm,count_insert hx hy hm]
    rcases lt_or_ge b (y-x) with h₁|h₁
    · have h₂ := hab.trans_lt h₁
      rw [ite_eq_left h₁,ite_eq_left h₂,min_eq_left h₁.le,min_eq_left h₂.le]
      constructor <;> linarith [ih.1,ih.2]
    rw [ite_eq_right h₁.not_gt,min_eq_right h₁]
    rcases lt_or_ge a (y-x) with h₂|h₂
    · rw [ite_eq_left h₂,min_eq_left h₂.le]
      constructor <;> linarith [ih.1,ih.2]
    rw [ite_eq_right h₂.not_gt,min_eq_right h₂]
    constructor <;> linarith [ih.1,ih.2]

end BerryTabor.Gap
