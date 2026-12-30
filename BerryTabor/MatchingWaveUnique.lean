module

public import BerryTabor.MatchingWaveOrder
public import BerryTabor.WeylLinear

@[expose] public section


/-!
# Uniqueness of the finite toroidal symbol

The operator remainder bounds each matrix entry. Along any sequence of
midpoints approaching the specified action, the first potentially
nonzero coefficient of the difference must vanish.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Filter Topology Symbol
open scoped ComplexConjugate

section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q : Family (Op J L)} (θ : ℝ → J → E)

theorem expand_entry (h : ℝ) (K : ℕ) (hp : ∀ i, Nice (p i)) (j : J) (n k : L) :
    inner ℂ (e j (n+k)) ((expand θ K p h) (e j n)) =
      ∑ i ∈ Finset.range K, (h:ℂ)^i * p i j (mid θ h k j n) k := by
  rw [expand,sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,quant_entry θ h (hp i)]
  simp

variable {θ}

theorem Represents.entry_bound (hp : Represents θ K Q p) (hr : Represents θ K Q r) :
    ∃ B : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (j : J) (n k : L),
      ‖∑ i ∈ Finset.range K, (h:ℂ)^i *
        (p i j (mid θ h k j n) k - r i j (mid θ h k j n) k)‖ ≤ B * h^K := by
  obtain ⟨A,_,ha⟩ := hp.error
  obtain ⟨B,_,hb⟩ := hr.error
  refine ⟨A+B,?_⟩
  filter_upwards [ha,hb] with h hA hB
  have hn : ‖expand θ K p h - expand θ K r h‖ ≤ (A+B) * h^K := by
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Q h) _).trans
      (add_le_add ((norm_sub_rev _ _).trans_le hA) hB)
  intro j n k
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← expand_entry θ h K hp.nice,
    ← expand_entry θ h K hr.nice,← inner_sub_right,← sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [e_norm,one_mul]
  exact ((expand θ K p h - expand θ K r h).le_opNorm _).trans
    (by rw [e_norm,mul_one]; exact hn)

end

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ℕ} {p r : ℕ → Modes J E L}
    {Q : Family (Op J L)} {θ : ℝ → J → E}

theorem Represents.unique (hp : Represents θ K Q p) (hr : Represents θ K Q r) :
    p = r := by
  obtain ⟨B,hB⟩ := hp.entry_bound hr
  funext s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hs : s < K
    · funext j x k
      obtain ⟨n,hn⟩ := mid_tendsto θ k j x
      let a (i : ℕ) (h : ℝ) :=
        p i j (mid θ h k j (n h)) k - r i j (mid θ h k j (n h)) k
      let b (i : ℕ) := p i j x k - r i j x k
      have ht (i) : Tendsto (a i) (𝓝[>] (0:ℝ)) (𝓝 (b i)) :=
        ((((hp.nice i).good k).smooth j).continuous.continuousAt.tendsto.comp hn).sub
          ((((hr.nice i).good k).smooth j).continuous.continuousAt.tendsto.comp hn)
      have ha (i) (hi : i < s) (h : ℝ) : a i h = 0 := by
        simp only [a,ih i hi,sub_self]
      exact sub_eq_zero.mp (leading_zero (C := B) hs ht ha (hB.mono fun h hh => hh j (n h) k))
    exact (hp.trunc s (not_lt.mp hs)).trans (hr.trunc s (not_lt.mp hs)).symm

end BerryTabor.Toroidal
