module

public import BerryTabor.RapidPrincipal
public import BerryTabor.WeylPower

@[expose] public section


/-! # Formal products for arbitrary angular series at finite semiclassical order -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Symbol Filter Topology Set
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Modes J E L}

variable {K : ℕ} {p r : ℕ → Modes J E L}
def pair (K m n : ℕ) (a b : Modes J E L) :=
  ∑ r ∈ Finset.range K, mono K (m+n+r) (productTerm a b r)

lemma pair_low (K m n : ℕ) (a b : Modes J E L) {i : ℕ} (hi : i < K) :
    pair K m n a b i = if m+n ≤ i then productTerm a b (i-(m+n)) else 0 := by
  rw [pair, Finset.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (i-(m+n)) (Finset.mem_range.mpr (by omega))]
    · unfold mono
      split
      · rfl
      · omega
    intro j _ hj
    simp [mono,show i ≠ m+n+j by omega]
  · exact Finset.sum_eq_zero fun j _ => by simp [mono,show i ≠ m+n+j by omega]

def productSeq (K : ℕ) (p r : ℕ → Modes J E L) :=
  ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, pair K i j (p i) (r j)

def commSeq (K : ℕ) (p r : ℕ → Modes J E L) :=
  productSeq K p r - productSeq K r p

lemma comm_split (K i : ℕ) (p r : ℕ → Modes J E L) :
    commSeq K p r i = ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
      (pair K m n (p m) (r n) i - pair K n m (r n) (p m) i) := by
  simp only [commSeq,productSeq,Pi.sub_apply,Finset.sum_apply,Finset.sum_sub_distrib]
  exact congrArg (_ - ·) Finset.sum_comm

lemma pair_cancel (a b : Modes J E L) {i m n : ℕ} (hi : i < K)
    (hc : i ≤ m+n ∨ a = 0 ∨ b = 0) :
    pair K m n a b i - pair K n m b a i = 0 := by
  rw [pair_low _ _ _ _ _ hi,pair_low _ _ _ _ _ hi,add_comm n m]
  split_ifs with h
  · rcases hc with h'|rfl|rfl
    · rw [Nat.sub_eq_zero_of_le h',productTerm_zero_comm,sub_self]
    · rw [productTerm_zero_left,productTerm_zero_right,sub_self]
    · rw [productTerm_zero_left,productTerm_zero_right,sub_self]
  · exact sub_self _

variable {m n i : ℕ}

lemma comm_zero 
    (hp : ∀ i < K, i < m → p i = 0) (hr : ∀ i < K, i < n → r i = 0)
    (hi : i < K) (hj : i < m+n+1) : commSeq K p r i = 0 := by
  rw [comm_split]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
    pair_cancel _ _ hi ?_
  by_cases h : x < m
  · exact Or.inr (Or.inl (hp x (Finset.mem_range.mp hx) h))
  by_cases k : y < n
  · exact Or.inr (Or.inr (hr y (Finset.mem_range.mp hy) k))
  exact Or.inl (by omega)


lemma comm_first (r : ℕ → Modes J E L)
    (hp : ∀ i < K, i < m → p i = 0) (hm : m+1 < K) :
    commSeq K p r (m+1) =
      productTerm (p m) (r 0) 1 - productTerm (r 0) (p m) 1 := by
  rw [comm_split,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [pair_low _ _ _ _ _ hm,pair_low _ _ _ _ _ hm]
      simp
    intro j _ hj
    exact pair_cancel _ _ hm (.inl (by omega))
  intro i hi hin
  refine Finset.sum_eq_zero fun j _ => pair_cancel _ _ hm ?_
  by_cases h : i < m
  · exact .inr (.inl (hp i (Finset.mem_range.mp hi) h))
  exact .inl (by omega)

end BerryTabor.Toroidal.RapidModes
