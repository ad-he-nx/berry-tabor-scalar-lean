module

public import BerryTabor.ConcentrationRapidDecay
public import BerryTabor.WeylRep

@[expose] public section


/-!
# Uniqueness of the rapid operator expansion

The operator remainder bounds each matrix entry. Along any sequence of
midpoints approaching the specified action, the first potentially
nonzero coefficient of the difference must vanish.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Topology Symbol
open scoped ComplexConjugate

section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E}

structure Represents (θ : ℝ → J → E) (K : ℕ) (Q : Family (Op J L))
    (p : ℕ → Modes J E L) : Prop where
  nice : ∀ i, RapidModes (p i)
  uniform : ∀ i, Uniform (p i)
  trunc : ∀ i, K ≤ i → p i = 0
  error : Remainder K (Q - expand θ K p)

end

section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] {K : ℕ} {p r : ℕ → Modes J E L}
    {Q : Family (Op J L)} (θ : ℝ → J → E)

theorem expand_entry (h : ℝ) (K : ℕ) (hp : ∀ i, RapidModes (p i)) (j : J) (n k : L) :
    inner ℂ (e j (n+k)) ((expand θ K p h) (e j n)) =
      ∑ i ∈ Finset.range K, (h:ℂ)^i * p i j (mid θ h k j n) k := by
  rw [expand,sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,RapidModes.quant_entry θ h (hp i)]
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
    [FiniteDimensional ℝ E]  {L : Submodule ℤ E} [DiscreteTopology L]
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

end BerryTabor.Toroidal.RapidModes

