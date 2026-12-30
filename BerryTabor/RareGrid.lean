module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Counting possible partners by slicing a lattice

After singling out one monotone action, write lattice labels as a transverse
integer vector and one integer height. Shifts cancel in coordinate differences.
We count the transverse choices and bound each vertical fibre by its diameter.
This proves the shell-mass bound directly, with no asymptotic lattice counts.
-/

open Finset

noncomputable section

namespace BerryTabor.Rare.Grid

variable {I : Type*} {n : ℕ}

def intBall (c : ℤ) (R : ℝ) : Finset ℤ := Icc (c - ⌊R⌋) (c + ⌊R⌋)

lemma mem_intBall {c z : ℤ} {R : ℝ} (hz : |(z : ℝ) - c| ≤ R) : z ∈ intBall c R := by
  have ha : c - z ≤ ⌊R⌋ := by
    refine Int.le_floor.mpr ?_
    rw [Int.cast_sub]
    linarith only [(abs_le.mp hz).1]
  have hb : z - c ≤ ⌊R⌋ := by
    refine Int.le_floor.mpr ?_
    rw [Int.cast_sub]
    exact (abs_le.mp hz).2
  rw [intBall, mem_Icc]
  omega

lemma card_intBall (c : ℤ) {R : ℝ} (hR : 0 ≤ R) :
    ((intBall c R).card : ℝ) ≤ 2 * R + 1 := by
  have hf : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hz : 0 ≤ c + ⌊R⌋ + 1 - (c - ⌊R⌋) := by omega
  rw [intBall, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hz]
  push_cast
  linarith only [Int.floor_le R]

/-- At fixed transverse coordinates the allowed heights lie in one short interval. -/
lemma fibre_count (s : Finset I) (z : I → ℤ) (h R : ℝ) (hh : 0 < h) (hR : 0 ≤ R)
    (hinj : Set.InjOn z (↑s : Set I))
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, h * |(z i : ℝ) - z j| ≤ R) :
    (s.card : ℝ) * h ≤ 2 * R + h := by
  rcases s.eq_empty_or_nonempty with h₀ | ⟨j, hj⟩
  · rw [h₀, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hc : s.card ≤ (intBall (z j) (R / h)).card := by
    refine card_le_card_of_injOn z ?_ hinj
    intro i hi
    apply mem_intBall
    rw [le_div_iff₀ hh, mul_comm]
    exact hdiam i hi j hj
  have hr := (Nat.cast_le (α := ℝ)).mpr hc
  refine (mul_le_mul_of_nonneg_right
    (hr.trans (card_intBall _ (div_nonneg hR hh.le))) hh.le).trans_eq ?_
  field_simp

/-- Count transverse integer vectors inside a coordinate box of radius S/h. -/
lemma transverse_count (c : Fin n → ℤ) {S h : ℝ} (hh : 0 < h) (hS : h ≤ S) :
    ((Fintype.piFinset (fun k => intBall (c k) (S / h))).card : ℝ) * h ^ n ≤
      (3 * S) ^ n := by
  have hS' := hh.le.trans hS
  have ha (k : Fin n) : ((intBall (c k) (S / h)).card : ℝ) ≤ 2 * (S / h) + 1 :=
    card_intBall _ (div_nonneg hS' hh.le)
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have hc : (∏ k : Fin n, ((intBall (c k) (S / h)).card : ℝ)) ≤
      (2 * (S / h) + 1) ^ n := by
    simpa using (prod_le_prod₀ (s := (univ : Finset (Fin n)))
      (f := fun k => ((intBall (c k) (S / h)).card : ℝ))
      (g := fun _ => 2 * (S / h) + 1)
      (fun _ _ => Nat.cast_nonneg _) (fun k _ => ha k))
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hh.le n)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hh.ne', one_mul]
  linarith only [hS]

/-- Count sites in a box of radius S with a vertical diameter constraint R.
The exponent on h is the dimension. -/
theorem slice_mass (s : Finset I) (x : I → Fin n → ℤ) (z : I → ℤ) (c : Fin n → ℤ)
    {h S R : ℝ} (hh : 0 < h) (hS : h ≤ S) (hR : 0 ≤ R)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → z i = z j → i = j)
    (hbox : ∀ i ∈ s, ∀ k, h * |(x i k : ℝ) - c k| ≤ S)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, x i = x j → h * |(z i : ℝ) - z j| ≤ R) :
    (s.card : ℝ) * h ^ (n + 1) ≤ (3 * S) ^ n * (2 * R + h) := by
  let T := Fintype.piFinset (fun k => intBall (c k) (S / h))
  have hm (i : I) (hi : i ∈ s) : x i ∈ T := by
    refine Fintype.mem_piFinset.mpr fun k => mem_intBall ?_
    rw [le_div_iff₀ hh, mul_comm]
    exact hbox i hi k
  let F (a : Fin n → ℤ) := s.filter (fun i => x i = a)
  have hc (a : Fin n → ℤ) : ((F a).card : ℝ) * h ≤ 2 * R + h := by
    refine fibre_count (F a) z h R hh hR ?_ ?_
    · intro i hi j hj he
      obtain ⟨hi', hxi⟩ := mem_filter.mp hi
      obtain ⟨hj', hxj⟩ := mem_filter.mp hj
      exact hinj i hi' j hj' (hxi.trans hxj.symm) he
    · intro i hi j hj
      obtain ⟨hi', hxi⟩ := mem_filter.mp hi
      obtain ⟨hj', hxj⟩ := mem_filter.mp hj
      exact hdiam i hi' j hj' (hxi.trans hxj.symm)
  have htotal : (s.card : ℝ) * h ≤ (T.card : ℝ) * (2 * R + h) := by
    calc
      _ = ∑ i ∈ s, h := by simp
      _ = ∑ a ∈ T, ∑ _ ∈ F a, h := (sum_fiberwise_of_maps_to hm (fun _ => h)).symm
      _ ≤ ∑ _ ∈ T, (2 * R + h) := sum_le_sum fun a _ => by simpa using hc a
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  calc
    _ = h ^ n * ((s.card : ℝ) * h) := by rw [pow_succ]; ring
    _ ≤ h ^ n * ((T.card : ℝ) * (2 * R + h)) :=
      mul_le_mul_of_nonneg_left htotal (pow_nonneg hh.le _)
    _ = (T.card : ℝ) * h ^ n * (2 * R + h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (transverse_count c hh hS) (by positivity)

/-- The energy constraint on each partner implies the vertical diameter
bound when the longitudinal derivative has a fixed positive lower bound. -/
theorem energy_slice_mass (s : Finset I) (x : I → Fin n → ℤ) (z : I → ℤ)
    (H : I → ℝ) (c : Fin n → ℤ) (E : ℝ)
    {h S A C m : ℝ} (hh : 0 < h) (hS : h ≤ S) (hA : 0 ≤ A) (hC : 0 ≤ C) (hm : 0 < m)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → z i = z j → i = j)
    (hbox : ∀ i ∈ s, ∀ k, h * |(x i k : ℝ) - c k| ≤ S)
    (hder : ∀ i ∈ s, ∀ j ∈ s, x i = x j → m * (h * |(z i : ℝ) - z j|) ≤ |H i - H j|)
    (hgate : ∀ i ∈ s, |H i - E| ≤ C * A * S) :
    (s.card : ℝ) * h ^ (n + 1) ≤
      (3 : ℝ) ^ n * (4 * C / m + 1) * S ^ n * (A * S + h) := by
  have hS' := hh.le.trans hS
  have hd : ∀ i ∈ s, ∀ j ∈ s, x i = x j → h * |(z i : ℝ) - z j| ≤ 2 * C * A * S / m := by
    intro i hi j hj he
    rw [le_div_iff₀ hm, mul_comm]
    have hj' := hgate j hj
    rw [abs_sub_comm] at hj'
    exact (hder i hi j hj he).trans <| (abs_sub_le _ E _).trans <| by
      linarith only [hgate i hi, hj']
  refine (slice_mass s x z c hh hS (by positivity) hinj hbox hd).trans ?_
  rw [mul_pow]
  have hp : (3 : ℝ)^n * S^n * (2 * (2 * C * A * S / m) + h) ≤
      3^n * S^n * ((4 * C / m + 1) * (A * S + h)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁ : 0 ≤ 4 * C * h / m := by positivity
    have h₂ : 0 ≤ A * S := by positivity
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁, h₂]
  exact hp.trans_eq (by ring)

end BerryTabor.Rare.Grid
