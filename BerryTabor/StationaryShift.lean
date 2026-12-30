module

public import BerryTabor.StationaryFamily

@[expose] public section


/-! # Classical amplitudes with powers of h and finite sums -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology

variable {X W : Type*}


namespace Expansion

def shift (f : Expansion X W) : Expansion X W where
  value h x w := h * f.value h x w
  coeff j x w := Nat.casesOn j 0 (fun i => f.coeff i x w)
  error k := by
    obtain ⟨B,hB,hb,he⟩ := f.error (k-1)
    refine ⟨B,hB,hb,?_⟩
    intro h hh hh' x w
    have hu := he h hh hh' x w
    cases k with
    | zero =>
      simp only [Nat.zero_sub,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] at hu ⊢
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hh').trans hu
    | succ k =>
      rw [Finset.sum_range_succ']
      change ‖(h:ℂ) * f.value h x w -
        ((∑ i ∈ Finset.range k, (h:ℂ)^(i+1) * f.coeff i x w) + (h:ℂ)^0 * 0)‖ ≤ _
      simp only [mul_zero,add_zero,pow_succ' (h:ℂ),
        mul_assoc,← Finset.mul_sum,← mul_sub]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le,pow_succ',mul_left_comm (B w)]
      exact mul_le_mul_of_nonneg_left hu hh.le

def higher (f : Expansion X W) (j : ℕ) := shift^[j] f

theorem higher_value (f : Expansion X W) (j : ℕ) (h : ℝ) (x : X) (w : W) :
    (f.higher j).value h x w = (h:ℂ)^j * f.value h x w := by
  induction j with
  | zero => simp [higher]
  | succ j ih =>
    rw [higher,Function.iterate_succ_apply',pow_succ',mul_assoc,← ih]
    rfl

theorem higher_coeff (f : Expansion X W) (i j : ℕ) (x : X) (w : W) :
    (f.higher j).coeff i x w = if j ≤ i then f.coeff (i-j) x w else 0 := by
  induction j generalizing i with
  | zero => simp [higher]
  | succ j ih =>
    rw [higher,Function.iterate_succ_apply']
    cases i with
    | zero => simp [shift]
    | succ i =>
      change (f.higher j).coeff i x w = _
      simp only [ih,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

end Expansion
end BerryTabor.Stationary
