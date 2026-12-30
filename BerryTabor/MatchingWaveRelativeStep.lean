module

public import BerryTabor.MatchingWaveRelativeDecay

@[expose] public section


/-!
# Weighted decay and spectral comparison in a fixed band

A contraction on the low spectral subspace converts a bound on one
action ball into a bound on the next. The residual δ includes the norm
of the omitted long angular jumps and a possible additional remainder.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set Filter Topology
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis κ ℂ H) {q : κ → ℝ} {M c u δ : ℝ}
    {B C S T : H →L[ℂ] H} (D : DiscreteBasis (relativeSum b q c B))

theorem relative_step {s t : Finset κ} (hs : IsSelfAdjoint (relativeSum b q c B))
    (hM : 1 ≤ M) (hc : |c| ≤ M) (hb : ‖B‖ ≤ 1/2)
    (ho : ∀ i ∉ t, 4*M ≤ q i+c) (hp : Propagates b s t S)
    (hu : ‖S‖ ≤ u) (hδ : ‖B-S‖ ≤ δ)
    {a : ℝ} (ha : 0 ≤ a) (hprev : GraphBound b D s M a) :
    GraphBound b D t M (2*(u*a+4*M*δ)) := by
  let r := 2*(u*a+4*M*δ)
  have hM' := zero_lt_one.trans_le hM
  have hn := (norm_nonneg _).trans hu
  have hd := (norm_nonneg _).trans hδ
  have hr : 0 ≤ r := by unfold r; positivity
  have he (n : ℕ) : GraphBound b D t M (r + 4*M*(1/2)^n) := by
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero,mul_one]
      exact (tail_norm b t _).trans ((low_weight b D hs hM hc hb x hx).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hr) (norm_nonneg _)))
    | succ n ih =>
      have h := relative_recurrence b D hs hM hc hb ho hp hu hδ (by positivity) hprev ih
      rw [show (r + 4*M*(1/2)^n)/2 + u*a + 4*M*δ = r + 4*M*(1/2)^(n+1)
        by unfold r; rw [pow_succ]; ring] at h
      exact h
  intro x hx
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (r + 4*M*(1/2)^n)*‖(x:H)‖) atTop (𝓝 (r*‖(x:H)‖)) by
      simpa using ((hl.const_mul (4*M)).const_add r).mul_const ‖(x:H)‖)
  exact .of_forall fun n => he n x hx

theorem relative_iteration (s : ℕ → Finset κ) (hs : IsSelfAdjoint (relativeSum b q c B))
    (hM : 1 ≤ M) (hc : |c| ≤ M) (hb : ‖B‖ ≤ 1/2)
    (ho : ∀ n, ∀ i ∉ s (n+1), 4*M ≤ q i+c) (hp : ∀ n, Propagates b (s n) (s (n+1)) S)
    (hu : ‖S‖ ≤ u) (hu' : u ≤ 1/4) (hδ : ‖B-S‖ ≤ δ) (n : ℕ) :
    GraphBound b D (s n) M (4*M*(2*u)^n + 16*M*δ) := by
  have hM' := zero_lt_one.trans_le hM
  have hn := (norm_nonneg _).trans hu
  have hd := (norm_nonneg _).trans hδ
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,mul_one]
    exact (tail_norm b _ _).trans ((low_weight b D hs hM hc hb x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)))
  | succ n ih =>
    intro x hx
    have he := relative_step b D hs hM hc hb (ho n) (hp n) hu hδ (by positivity) ih x hx
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right hu' (mul_nonneg hM'.le hd)]

omit [CompleteSpace H] in
theorem window_error {s : Finset κ} (he : ∀ i ∈ s, T (b i) = S (b i))
    (hS : ‖S‖ ≤ u) (hT : ‖T‖ ≤ u) (hu : u ≤ 1/4)
    (hB : ‖B-S‖ ≤ δ) (hC : ‖C-T‖ ≤ δ) (x : H) :
    ‖C x - B x‖ ≤ ‖tailOp b s x‖ + 2*δ*‖x‖ := by
  have hw : T (window b s x) = S (window b s x) := by
    rw [window,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul,map_smul,he i hi]
  have hid : T x - S x = (T-S) (tailOp b s x) := by
    change T x - S x = T (x - window b s x) - S (x - window b s x)
    rw [map_sub,map_sub,hw,sub_sub_sub_cancel_right]
  have h₁ : ‖T x - S x‖ ≤ ‖tailOp b s x‖ := by
    rw [hid]
    exact ((T-S).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith)))
  have h₂ : ‖(C-T) x‖ ≤ δ*‖x‖ := ((C-T).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have h₃ : ‖(B-S) x‖ ≤ δ*‖x‖ := ((B-S).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hi : C x - B x = (T x - S x) + (C-T) x - (B-S) x := by
    change _ = _ + (C x - T x) - (B x - S x)
    abel
  rw [hi]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans (le_of_eq (by ring)))

theorem near_of_relative (s : ℕ → Finset κ) (hs : IsSelfAdjoint (relativeSum b q c B))
    (hM : 1 ≤ M) (hc : |c| ≤ M) (hb : ‖B‖ ≤ 1/2)
    (ho : ∀ n, ∀ i ∉ s (n+1), 4*M ≤ q i+c) (hp : ∀ n, Propagates b (s n) (s (n+1)) S)
    (hu : ‖S‖ ≤ u) (ht : ‖T‖ ≤ u) (hu' : u ≤ 1/4)
    (hδ : ‖B-S‖ ≤ δ) (hδ' : ‖C-T‖ ≤ δ) (n : ℕ)
    (he : ∀ i ∈ s n, T (b i) = S (b i)) {ε : ℝ}
    (hw : 4*M*(2*u)^n + 24*M*δ < ε) :
    NearBand D (relativeSum b q c C) M ε := by
  have hd := (norm_nonneg _).trans hδ
  refine ⟨_,hw,fun x hx => ⟨x,rfl,?_⟩⟩
  let z := weighted b q c x
  change ‖multiplier b q x + C z - (multiplier b q x + B z)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact (window_error b he hu ht hu' hδ hδ' z).trans ((add_le_add
    (relative_iteration b D s hs hM hc hb ho hp hu hu' hδ n x hx)
    (mul_le_mul_of_nonneg_left (low_weight b D hs hM hc hb x hx)
      (by positivity : 0 ≤ 2*δ))).trans (le_of_eq (by ring)))

end BerryTabor.Toroidal
