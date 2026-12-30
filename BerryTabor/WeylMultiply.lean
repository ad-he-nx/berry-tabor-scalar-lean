module

public import BerryTabor.WeylPower
public import BerryTabor.RareWaveCompose

@[expose] public section


/-! # Multiplication of finite-order Weyl expansions -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}

variable {s t : Finset L}

def pair (s t : Finset L) (K m n : ℕ) (a b : Modes J E L) :=
  ∑ r ∈ Finset.range K, mono K (m+n+r) (productTerm s t a b r)

omit [Fintype J] in
lemma pair_low (s t : Finset L) (K m n : ℕ) (a b : Modes J E L) {i : ℕ} (hi : i < K) :
    pair s t K m n a b i = if m+n ≤ i then productTerm s t a b (i-(m+n)) else 0 := by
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

omit [Fintype J] in
lemma power_sum (θ : ℝ → J → E) (K m : ℕ) (p : ℕ → Modes J E L) :
    liftPower m (expand θ K p) = ∑ i ∈ Finset.range K, basic θ (m+i) (p i) := by
  funext h
  simp only [liftPower,expand,Finset.smul_sum,Finset.sum_apply,basic,pow_add,smul_smul]


theorem basic_mul (θ : ℝ → J → E) (K m n : ℕ)
    (ha : Nice a) (hb : Nice b) (hs : Supported a s) (ht : Supported b t) :
    Represents θ K (basic θ m a * basic θ n b) (pair s t K m n a b) := by
  have hh : Represents θ K (liftPower (m+n) (expand θ K (productTerm s t a b)))
      (pair s t K m n a b) := by
    rw [power_sum,pair]
    exact Represents.sum _ fun i _ => basic_rep θ _ _ (ha.productTerm hb s t i)
  apply hh.perturb
  have he := (lift_order (m+n) (compose θ K ha hb hs ht)).weaken
    (show K ≤ m+n+K by omega)
  convert he using 1
  funext h
  simp only [basic,liftPower,Pi.sub_apply,Pi.mul_apply,smul_sub,pow_add]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  let T := (quant θ h a).restrictScalars ℝ
  change h ^ m • T (h ^ n • (quant θ h b) v) = (h^m * h^n) • T ((quant θ h b) v)
  rw [map_smul,smul_smul]

def productSeq (s t : ℕ → Finset L) (K : ℕ) (p r : ℕ → Modes J E L) :=
  ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, pair (s i) (t j) K i j (p i) (r j)

theorem Represents.mul (hp : Represents θ K Q p) (hr : Represents θ K W r)
    {s t : ℕ → Finset L} (hs : ∀ i, Supported (p i) (s i))
    (ht : ∀ i, Supported (r i) (t i)) :
    Represents θ K (Q * W) (productSeq s t K p r) := by
  refine Represents.perturb ?_ (hp.mul_error hr)
  rw [expand_sum,expand_sum,Finset.sum_mul,productSeq]
  refine Represents.sum _ fun i _ => ?_
  rw [Finset.mul_sum]
  exact Represents.sum _ fun j _ =>
    basic_mul θ _ i j (hp.nice i) (hr.nice j) (hs i) (ht j)

end BerryTabor.Toroidal
