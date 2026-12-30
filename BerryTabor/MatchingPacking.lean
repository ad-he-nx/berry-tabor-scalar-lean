module

public import BerryTabor.MatchingFourier
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section


/-!
# Counting separated points in slabs

A packing argument proves the needed lattice estimate in frequency space.
For each nonzero direction a reflection takes the normal to the first axis.
Index the resulting box by cubes of side a. No two points separated by more
than √d a can have the same index. No regularity of the normal direction or
lower bound on its angle to the lattice is needed.
-/

noncomputable section

namespace BerryTabor.Matching

open Finset
open scoped InnerProductSpace

variable {ι J V : Type*} [Fintype J]

private theorem diff_le_of_floor_eq {a x y b : ℝ} (ha : 0 < a) (hy : |y| ≤ b)
    (heq : ⌊(x + b) / a⌋₊ = ⌊(y + b) / a⌋₊) : x - y ≤ a := by
  have h := Nat.lt_floor_add_one ((x + b) / a)
  rw [heq] at h
  have h' : (x + b) / a < (y + b) / a + 1 := h.trans_le <|
    add_le_add_left (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hy).1]) ha.le)) _
  rw [show (1 : ℝ) = a / a by rw [div_self ha.ne'], ← add_div, div_lt_div_iff_of_pos_right ha] at h'
  linarith

/-- Count a separated family in a rectangular box with possibly unequal widths. -/
theorem packing_box (s : Finset ι) (y : ι → EuclideanSpace ℝ J) (b : J → ℝ)
    {a : ℝ} (ha : 0 < a) (hb : ∀ j, 0 ≤ b j)
    (hbox : ∀ i ∈ s, ∀ j, |y i j| ≤ b j)
    (hsep : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * a < ‖y i - y l‖) :
    (s.card : ℝ) * a ^ Fintype.card J ≤ ∏ j, (2 * b j + a) := by
  classical
  let code (i : ι) (j : J) := ⌊(y i j + b j) / a⌋₊
  let n (j : J) := ⌊(2 * b j) / a⌋₊ + 1
  have hmap : Set.MapsTo code (s : Set ι)
      (Fintype.piFinset (fun j => range (n j)) : Finset (J → ℕ)) := by
    intro i hi
    apply Fintype.mem_piFinset.mpr
    intro j
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp (hbox i hi j)).2] : y i j + b j ≤ 2 * b j) ha.le)
  have hinj : Set.InjOn code (s : Set ι) := by
    intro i hi l hl hcode
    by_contra hne
    apply (hsep i hi l hl hne).not_ge
    have hc (j : J) : |y i j - y l j| ≤ a := abs_sub_le_iff.mpr
      ⟨diff_le_of_floor_eq ha (hbox l hl j) (congrFun hcode j),
       diff_le_of_floor_eq ha (hbox i hi j) (congrFun hcode.symm j)⟩
    rw [EuclideanSpace.norm_eq]
    calc
      _ ≤ Real.sqrt (∑ _j : J, a ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply sum_le_sum
        intro j _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
      _ = Real.sqrt (Fintype.card J : ℝ) * a := by
        rw [sum_const, nsmul_eq_mul, card_univ, Real.sqrt_mul (by positivity),
          Real.sqrt_sq ha.le]
  have hcard := card_le_card_of_injOn code hmap hinj
  simp only [Fintype.card_piFinset, card_range] at hcard
  calc
    (s.card : ℝ) * a ^ Fintype.card J ≤ ((∏ j, n j : ℕ) : ℝ) * a ^ Fintype.card J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ∏ j, ((n j : ℝ) * a) := by rw [Nat.cast_prod, prod_mul_distrib, prod_const, card_univ]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      have h := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (hb j)) ha.le)
      rw [le_div_iff₀ ha] at h
      dsimp [n]
      push_cast
      linarith

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Rotate a direction onto a chosen coordinate by a single reflection. -/
theorem axis_coordinates (B : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) (k : V) (j₀ : J) :
    ∃ U : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ J, ∀ v, inner ℝ k v = ‖k‖ * U v j₀ := by
  classical
  let w := EuclideanSpace.single j₀ ‖k‖
  let R := (ℝ ∙ (B k - w))ᗮ.reflection
  let U := B.trans R
  have he : U k = w := Submodule.reflection_sub (by simp [w])
  refine ⟨U, fun v => ?_⟩
  rw [← U.inner_map_map k v, he, EuclideanSpace.inner_single_left]
  simp

/-- The box estimate for a slab through the origin, in an arbitrary direction. -/
theorem packing_slab (s : Finset ι) (y : ι → V) (B : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (j₀ : J) (k : V) (hk : k ≠ 0) {a M W : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hbound : ∀ i ∈ s, ‖y i‖ ≤ M)
    (hslab : ∀ i ∈ s, |inner ℝ k (y i)| ≤ W * ‖k‖)
    (hsep : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * a < ‖y i - y l‖) :
    (s.card : ℝ) * a ^ Fintype.card J ≤
      (2 * W + a) * (2 * M + a) ^ (Fintype.card J - 1) := by
  classical
  obtain ⟨U, hU⟩ := axis_coordinates B k j₀
  let b (j : J) := if j = j₀ then W else M
  have hb (j : J) : 0 ≤ b j := by unfold b; split <;> assumption
  have hbox (i : ι) (hi : i ∈ s) (j : J) : |U (y i) j| ≤ b j := by
    by_cases hj : j = j₀
    · subst j
      simp only [b, ite_true]
      have h := hslab i hi
      rw [hU, abs_mul, abs_norm, mul_comm W] at h
      exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hk)
    · rw [← Real.norm_eq_abs, show b j = M by simp [b, hj]]
      exact (PiLp.norm_apply_le _ _).trans ((U.norm_map _).le.trans (hbound i hi))
  have hs : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * a < ‖U (y i) - U (y l)‖ := by
    intro i hi l hl hne
    rw [← map_sub, U.norm_map]
    exact hsep i hi l hl hne
  refine (packing_box s (fun i => U (y i)) b ha hb hbox hs).trans_eq ?_
  rw [← mul_prod_erase _ _ (mem_univ j₀)]
  have he : ∏ j ∈ univ.erase j₀, (2 * b j + a) =
      ∏ _j ∈ univ.erase j₀, (2 * M + a) := by
    apply prod_congr rfl
    intro j hj
    simp [b, (mem_erase.mp hj).1]
  rw [he, prod_const, card_erase_of_mem (mem_univ j₀), card_univ]
  simp [b]

/-- The factor left by rectangular packing on a fixed frequency chart. -/
def slabFactor (d : ℕ) (M c : ℝ) : ℝ :=
  (2 + c) * (2 * M + c) ^ (d - 1) / c ^ d

theorem slabFactor_nonneg (d : ℕ) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    0 ≤ slabFactor d M c := by unfold slabFactor; positivity

/-- At separation proportional to h, the per-label mass is h^d. -/
theorem packing_slab_scaled (s : Finset ι) (y : ι → V)
    (B : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) (j₀ : J) (k : V) (hk : k ≠ 0)
    {c h M W : ℝ} (hc : 0 < c) (hh : 0 < h) (hh' : h ≤ 1) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hbound : ∀ i ∈ s, ‖y i‖ ≤ M)
    (hslab : ∀ i ∈ s, |inner ℝ k (y i)| ≤ W * ‖k‖)
    (hsep : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * (c * h) < ‖y i - y l‖) :
    (s.card : ℝ) * h ^ Fintype.card J ≤ slabFactor (Fintype.card J) M c * (W + h) := by
  let d := Fintype.card J
  have hp := packing_slab s y B j₀ k hk (mul_pos hc hh) hM hW hbound hslab hsep
  have hw : 2 * W + c * h ≤ (2 + c) * (W + h) := by nlinarith
  have hm : 2 * M + c * h ≤ 2 * M + c := by nlinarith
  calc
    (s.card : ℝ) * h ^ d ≤ ((2 * W + c * h) * (2 * M + c * h) ^ (d - 1)) / c ^ d := by
      apply (le_div_iff₀ (pow_pos hc _)).mpr
      rw [mul_assoc, ← mul_pow, mul_comm h c]
      exact hp
    _ ≤ ((2 + c) * (W + h) * (2 * M + c) ^ (d - 1)) / c ^ d :=
      div_le_div_of_nonneg_right
        (mul_le_mul hw (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity))
        (by positivity)
    _ = slabFactor d M c * (W + h) := by unfold slabFactor; ring

omit [InnerProductSpace ℝ V] in
/-- A fixed packing scale for a discrete lattice. -/
theorem lattice_separation (L : Submodule ℤ V) [DiscreteTopology L] (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ k l : L, k ≠ l → Real.sqrt (d : ℝ) * a < ‖(k : V) - (l : V)‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L)) 0 rfl
  refine ⟨r / (Real.sqrt (d : ℝ) + 1), by positivity, ?_⟩
  intro k l hne
  have hlt : Real.sqrt (d : ℝ) * (r / (Real.sqrt (d : ℝ) + 1)) < r := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  apply hlt.trans_le
  by_contra! h
  have hm : k - l ∈ Metric.ball (0 : L) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact h
  exact hne (sub_eq_zero.mp (hball hm))

/-- The constant in the bound for the number of frequencies of length ≤ R. -/
def modeFactor (d : ℕ) (a : ℝ) : ℝ := ((2 + a) / a) ^ d

theorem packing_modes (L : Submodule ℤ V) (t : Finset L)
    (B : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R)
    (hbound : ∀ k ∈ t, ‖k‖ ≤ R)
    (hsep : ∀ k l : L, k ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * a < ‖(k : V) - (l : V)‖) :
    (t.card : ℝ) ≤ modeFactor (Fintype.card J) a * R ^ Fintype.card J := by
  have hbox (k : L) (hk : k ∈ t) (j : J) : |B (k : V) j| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans ((B.norm_map _).le.trans (hbound k hk))
  have hs : ∀ k ∈ t, ∀ l ∈ t, k ≠ l →
      Real.sqrt (Fintype.card J : ℝ) * a < ‖B (k : V) - B (l : V)‖ := by
    intro k _ l _ hne
    rw [← map_sub, B.norm_map]
    exact hsep k l hne
  have hp := packing_box t (fun k => B (k : V)) (fun _ => R) ha
    (fun _ => zero_le_one.trans hR) hbox hs
  rw [prod_const, card_univ] at hp
  let d := Fintype.card J
  have hu : 2 * R + a ≤ (2 + a) * R := by nlinarith
  have hR' : 0 ≤ R := zero_le_one.trans hR
  calc
    (t.card : ℝ) ≤ (2 * R + a) ^ d / a ^ d := (le_div_iff₀ (by positivity)).mpr hp
    _ ≤ ((2 + a) * R) ^ d / a ^ d :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    _ = modeFactor d a * R ^ d := by rw [modeFactor, mul_pow, div_pow, div_mul_eq_mul_div]

end BerryTabor.Matching
