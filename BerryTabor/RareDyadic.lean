module

public import BerryTabor.RareGrid
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section


/-!
# Within-cube pairs, summed over dyadic shells

Here `n + 2` is the action dimension, `ε` is the mass of one site, `δ` is
distance from a fixed first site and `w` is the integrated pair contribution.
Only partners of strictly positive weight need to be counted. Shells smaller
than the lattice spacing are automatically empty.
-/

open Finset

noncomputable section

namespace BerryTabor.Rare.Grid

variable {I : Type*}

def radius (r : ℝ) (k : ℕ) := r * (1 / 2 : ℝ) ^ k

lemma radius_pos {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 < radius r k := by
  unfold radius
  positivity

lemma radius_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : radius r k ≤ r :=
  mul_le_of_le_one_right hr (pow_le_one₀ (by norm_num) (by norm_num))

lemma radius_succ (r : ℝ) (k : ℕ) : radius r (k+1) = radius r k / 2 := by
  unfold radius
  rw [pow_succ]
  ring

lemma radius_sum_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (∑ k ∈ range N, radius r k) ≤ 2 * r := by
  have hp : 0 ≤ (1 / 2 : ℝ)^N := by positivity
  have hs : (∑ k ∈ range N, (1 / 2 : ℝ)^k) ≤ 2 := by
    linarith only [geom_sum_mul (1 / 2 : ℝ) N, hp]
  unfold radius
  rw [← mul_sum, mul_comm 2 r]
  exact mul_le_mul_of_nonneg_left hs hr

lemma cover {δ r : ℝ} {N : ℕ} (hN : radius r N < δ) (hd : δ ≤ r) :
    ∃ k ∈ range N, radius r k / 2 < δ ∧ δ ≤ radius r k := by
  induction N with
  | zero =>
    simp [radius] at hN
    exact (hN.not_ge hd).elim
  | succ N ih =>
    rw [radius_succ] at hN
    rcases le_or_gt δ (radius r N) with h | h
    · exact ⟨N, mem_range.mpr (Nat.lt_succ_self _), hN, h⟩
    · obtain ⟨k, hk, hkl, hku⟩ := ih h
      exact ⟨k, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)), hkl, hku⟩

def annulus (s : Finset I) (δ w : I → ℝ) (S : ℝ) :=
  s.filter (fun i => 0 < w i ∧ S / 2 < δ i ∧ δ i ≤ S)

lemma sum_le_annuli (s : Finset I) (δ w : I → ℝ) {r h : ℝ} {N : ℕ}
    (hN : radius r N < h) (hd : ∀ i ∈ s, 0 < w i → h ≤ δ i ∧ δ i ≤ r) :
    (∑ i ∈ s, w i) ≤ ∑ k ∈ range N, ∑ i ∈ annulus s δ w (radius r k), w i := by
  unfold annulus
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hu (k : ℕ) (_ : k ∈ range N) :
      0 ≤ if 0 < w i ∧ radius r k / 2 < δ i ∧ δ i ≤ radius r k then w i else 0 := by
    split
    · rename_i h'
      exact h'.1.le
    · exact le_rfl
  by_cases hw : 0 < w i
  · obtain ⟨hl, hh⟩ := hd i hi hw
    obtain ⟨k, hk, ha⟩ := cover (hN.trans_le hl) hh
    have hc := single_le_sum hu hk
    simpa only [hw, ha.1, ha.2, and_self, ↓reduceIte] using hc
  · exact (le_of_not_gt hw).trans (sum_nonneg hu)

/-- Multiply the shell mass by the worst-case pair weight in that shell. -/
theorem annulus_weight_le (s : Finset I) (δ w : I → ℝ) (n : ℕ)
    {h A S ε C D : ℝ} (hh : 0 < h) (hA : 0 < A) (hS : 0 < S)
    (he : 0 < ε) (hD : 0 ≤ D)
    (hc : ((annulus s δ w S).card : ℝ) * ε ≤ C * S ^ (n + 1) * (A * S + h))
    (hw : ∀ i ∈ s, 0 < w i → w i ≤ D * ε^2 / (A * δ i)) :
    (∑ i ∈ annulus s δ w S, w i) ≤
      2 * D * C * ε * (S ^ (n + 1) + (h / A) * S ^ n) := by
  have hb (i : I) (hi : i ∈ annulus s δ w S) :
      w i ≤ 2 * D * ε^2 / (A * S) := by
    obtain ⟨hi', hp, hlo, _⟩ := mem_filter.mp hi
    have hδ : 0 < δ i := (half_pos hS).trans hlo
    refine (hw i hi' hp).trans ?_
    have hden : 0 < A * (S / 2) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) hden
      (mul_le_mul_of_nonneg_left hlo.le hA.le)).trans_eq ?_
    field_simp
  calc
    _ ≤ ∑ _ ∈ annulus s δ w S, 2 * D * ε^2 / (A * S) := sum_le_sum hb
    _ = ((annulus s δ w S).card : ℝ) * ε * (2 * D * ε / (A * S)) := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ C * S ^ (n + 1) * (A * S + h) * (2 * D * ε / (A * S)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [pow_succ]
      field_simp

/-- All shells, with the borderline dimension-two term retained. -/
theorem dyadic_weight_le (s : Finset I) (δ w : I → ℝ) (n N : ℕ)
    {h A r ε C D : ℝ} (hh : 0 < h) (hA : 0 < A) (hr : 0 < r) (hr' : r ≤ 1)
    (he : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : radius r N < h)
    (hd : ∀ i ∈ s, 0 < w i → h ≤ δ i ∧ δ i ≤ r)
    (hc : ∀ S, h ≤ S → ((annulus s δ w S).card : ℝ) * ε ≤ C * S ^ (n + 1) * (A * S + h))
    (hw : ∀ i ∈ s, 0 < w i → w i ≤ D * ε^2 / (A * δ i)) :
    (∑ i ∈ s, w i) ≤ 2 * D * C * ε * (2 * r ^ (n + 1) + N * (h / A)) := by
  have hc' (S : ℝ) (hS : 0 < S) :
      ((annulus s δ w S).card : ℝ) * ε ≤ C * S ^ (n + 1) * (A * S + h) := by
    rcases le_or_gt h S with hs | hs
    · exact hc S hs
    · have hempty : annulus s δ w S = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
        obtain ⟨hi', hp, _, hhi⟩ := mem_filter.mp hi
        exact hs.not_ge ((hd i hi' hp).1.trans hhi)
      rw [hempty, card_empty, Nat.cast_zero, zero_mul]
      positivity
  have hk (k : ℕ) (_ : k ∈ range N) :
      (∑ i ∈ annulus s δ w (radius r k), w i) ≤
        2 * D * C * ε * (r ^ n * radius r k + h / A) := by
    have hs := radius_pos hr k
    have hu := radius_le hr.le k
    refine (annulus_weight_le s δ w n hh hA hs he hD (hc' _ hs) hw).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hu _) hs.le)
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le (hu.trans hr')))
  refine (sum_le_annuli s δ w hN hd).trans ((sum_le_sum hk).trans ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc₁ := mul_le_mul_of_nonneg_left (radius_sum_le hr.le N) (pow_nonneg hr.le n)
  rw [pow_succ]
  linarith only [hc₁]

end BerryTabor.Rare.Grid
