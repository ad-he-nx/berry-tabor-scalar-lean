module

public import BerryTabor.MatchingWaveDecay

@[expose] public section


/-!
# Iterating finite propagation on an entire low spectral subspace
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set Filter Topology
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis κ ℂ H)
    {B : H →L[ℂ] H} {q : κ → ℝ} {M : ℝ} (D : DiscreteBasis (perturbed b q B))

def RestrictedBound (s : Finset κ) (M c : ℝ) : Prop :=
  ∀ x : H, D.Low M x → ‖tailOp b s x‖ ≤ c * ‖x‖

theorem decay_recurrence {s t : Finset κ} (hs : IsSelfAdjoint B)
    (hM : 1 ≤ M) (ho : ∀ i ∉ t, 2*M ≤ q i) (hp : Propagates b s t B)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hprev : RestrictedBound b D s M a) (hcurr : RestrictedBound b D t M c) :
    RestrictedBound b D t M ((c + ‖B‖*a)/2) := by
  intro x hx
  let y : (perturbed b q B).domain := ⟨x,D.low_dom hx⟩
  have hn : 0 ≤ M := by linarith
  obtain ⟨hy,hz⟩ := D.low_apply (perturbed_selfAdjoint _ _ hs) hn y hx
  have h₁ : ‖tailOp b t (perturbed b q B y)‖ ≤ c * (M * ‖x‖) :=
    (hcurr _ hy).trans (mul_le_mul_of_nonneg_left hz hc)
  have h₂ : ‖tailOp b t (B x)‖ ≤ ‖B‖ * (a * ‖x‖) :=
    (tail_bound b s t hp x).trans (mul_le_mul_of_nonneg_left (hprev x hx) (norm_nonneg _))
  have he : multiplier b q y = perturbed b q B y - B x := by
    change multiplier b q y = B x + multiplier b q y - B x
    abel
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*M)
  calc
    _ ≤ ‖tailOp b t (multiplier b q y)‖ := tail_lower b t (by positivity) ho y
    _ ≤ c * (M * ‖x‖) + ‖B‖ * (a * ‖x‖) := by
      rw [he,map_sub]
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ c * (M * ‖x‖) + M * (‖B‖ * (a * ‖x‖)) :=
      add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hM)
    _ = _ := by ring

theorem decay_step {s t : Finset κ} (hs : IsSelfAdjoint B)
    (hM : 1 ≤ M) (ho : ∀ i ∉ t, 2*M ≤ q i) (hp : Propagates b s t B)
    {a : ℝ} (ha : 0 ≤ a) (hprev : RestrictedBound b D s M a) :
    RestrictedBound b D t M (‖B‖*a) := by
  have hu (n : ℕ) : RestrictedBound b D t M (‖B‖*a + (1/2)^n) := by
    induction n with
    | zero =>
      intro x _
      rw [pow_zero]
      exact (tail_norm b t x).trans (le_mul_of_one_le_left (norm_nonneg _)
        (le_add_of_nonneg_left (by positivity)))
    | succ n ih =>
      have h := decay_recurrence b D hs hM ho hp ha (by positivity) hprev ih
      rw [show (‖B‖*a + (1/2)^n + ‖B‖*a)/2 = ‖B‖*a + (1/2)^(n+1) by rw [pow_succ]; ring] at h
      exact h
  intro x hx
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (‖B‖*a + (1/2)^n)*‖x‖) atTop (𝓝 (‖B‖*a*‖x‖)) by
      simpa using (hl.const_add (‖B‖*a)).mul_const ‖x‖)
  exact .of_forall fun n => hu n x hx

theorem decay_iteration (s : ℕ → Finset κ) (hs : IsSelfAdjoint B)
    (hM : 1 ≤ M) (ho : ∀ n, ∀ i ∉ s (n+1), 2*M ≤ q i)
    (hp : ∀ n, Propagates b (s n) (s (n+1)) B) (n : ℕ) :
    RestrictedBound b D (s n) M (‖B‖^n) := by
  induction n with
  | zero =>
    intro x _
    rw [pow_zero,one_mul]
    exact tail_norm b _ _
  | succ n ih =>
    rw [pow_succ']
    exact decay_step b D hs hM (ho n) (hp n) (by positivity) ih

theorem low_error (s : ℕ → Finset κ) (hs : IsSelfAdjoint B)
    (hM : 1 ≤ M) (ho : ∀ n, ∀ i ∉ s (n+1), 2*M ≤ q i)
    (hp : ∀ n, Propagates b (s n) (s (n+1)) B) (n : ℕ)
    {C : H →L[ℂ] H} (he : ∀ i ∈ s n, C (b i) = B (b i))
    {x : H} (hx : D.Low M x) :
    ‖C x - B x‖ ≤ ((‖C‖+‖B‖)*‖B‖^n) * ‖x‖ := by
  have hw : C (window b (s n) x) = B (window b (s n) x) := by
    rw [window,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul,map_smul,he i hi]
  have hid : C x - B x = (C-B) (tailOp b (s n) x) := by
    change C x - B x = C (x - window b (s n) x) - B (x - window b (s n) x)
    rw [map_sub,map_sub,hw,sub_sub_sub_cancel_right]
  rw [hid,mul_assoc]
  exact ((C-B).le_opNorm _).trans (mul_le_mul (norm_sub_le _ _)
    (decay_iteration b D s hs hM ho hp n x hx) (norm_nonneg _) (by positivity))

end BerryTabor.Toroidal
