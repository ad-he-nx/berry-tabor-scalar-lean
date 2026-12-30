module

public import BerryTabor.WeylMultiply
public import BerryTabor.RareWaveSupport
public import BerryTabor.RareWavePrincipal

@[expose] public section


/-! # The commutator gains a full order and its first coefficient is explicit -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}

variable {s t : ℕ → Finset L}

def commSeq (s t : ℕ → Finset L) (K : ℕ) (p r : ℕ → Modes J E L) :=
  productSeq s t K p r - productSeq t s K r p

theorem Represents.bracket (hp : Represents θ K Q p) (hr : Represents θ K W r)
    (hs : ∀ i, Supported (p i) (s i)) (ht : ∀ i, Supported (r i) (t i)) :
    Represents θ K (Symbol.bracket Q W) (commSeq s t K p r) := by
  have hh := (hp.mul hr hs ht).add ((hr.mul hp ht hs).smul (-1))
  have he : (-1:ℝ) • (W*Q) = -(W*Q) := by
    funext h
    apply ContinuousLinearMap.ext
    intro v
    change (-1:ℝ) • ((W*Q) h v) = -((W*Q) h v)
    exact neg_one_smul ℝ _
  rw [he,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg] at hh
  exact hh

omit [Fintype J] in
lemma comm_split (s t : ℕ → Finset L) (K i : ℕ) (p r : ℕ → Modes J E L) :
    commSeq s t K p r i = ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
      (pair (s m) (t n) K m n (p m) (r n) i - pair (t n) (s m) K n m (r n) (p m) i) := by
  simp only [commSeq,productSeq,Pi.sub_apply,Finset.sum_apply,Finset.sum_sub_distrib]
  exact congrArg (_ - ·) Finset.sum_comm

omit [Fintype J] in
lemma pair_cancel (s t : Finset L) (a b : Modes J E L) {i m n : ℕ} (hi : i < K)
    (hc : i ≤ m+n ∨ a = 0 ∨ b = 0) :
    pair s t K m n a b i - pair t s K n m b a i = 0 := by
  rw [pair_low _ _ _ _ _ _ _ hi,pair_low _ _ _ _ _ _ _ hi,add_comm n m]
  split_ifs with h
  · rcases hc with h'|rfl|rfl
    · rw [Nat.sub_eq_zero_of_le h',productTerm_zero_comm,sub_self]
    · rw [productTerm_zero_left,productTerm_zero_right,sub_self]
    · rw [productTerm_zero_left,productTerm_zero_right,sub_self]
  · exact sub_self _

variable {m n i : ℕ}

omit [Fintype J] in
lemma comm_zero (s t : ℕ → Finset L)
    (hp : ∀ i < K, i < m → p i = 0) (hr : ∀ i < K, i < n → r i = 0)
    (hi : i < K) (hj : i < m+n+1) : commSeq s t K p r i = 0 := by
  rw [comm_split]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
    pair_cancel _ _ _ _ hi ?_
  by_cases h : x < m
  · exact Or.inr (Or.inl (hp x (Finset.mem_range.mp hx) h))
  by_cases k : y < n
  · exact Or.inr (Or.inr (hr y (Finset.mem_range.mp hy) k))
  exact Or.inl (by omega)


omit [Fintype J] in
lemma comm_first (s t : ℕ → Finset L) (r : ℕ → Modes J E L)
    (hp : ∀ i < K, i < m → p i = 0) (hm : m+1 < K) :
    commSeq s t K p r (m+1) =
      productTerm (s m) (t 0) (p m) (r 0) 1 - productTerm (t 0) (s m) (r 0) (p m) 1 := by
  rw [comm_split,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [pair_low _ _ _ _ _ _ _ hm,pair_low _ _ _ _ _ _ _ hm]
      simp
    intro j _ hj
    exact pair_cancel _ _ _ _ hm (.inl (by omega))
  intro i hi hin
  refine Finset.sum_eq_zero fun j _ => pair_cancel _ _ _ _ hm ?_
  by_cases h : i < m
  · exact .inr (.inl (hp i (Finset.mem_range.mp hi) h))
  exact .inl (by omega)

end BerryTabor.Toroidal
