module

public import BerryTabor.RareRapidPatch
public import BerryTabor.RarePolar

@[expose] public section


/-!
# Local gains for a Gram operator with leading coefficient one

Multiplication on the left preserves the action support of a symbol
expansion. If the expansion vanishes up to order n, its n-th coefficient
is multiplied by the leading coefficient of the left factor. In
particular each application of I−G gains a power on a region where
the leading coefficient of G is one.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Polar

open Symbol IntegralActions

abbrev Series (d : ℕ) := Toroidal.RapidModes.Coefficients d

variable {d n i K : ℕ} {S : Set (Space d)} {p q r : Series d}

open Toroidal.RapidModes

def oneMode (d : ℕ) : Modes Unit (Space d) (lattice d) :=
  Symbol.principal 1 (lattice d)

def UnitOn (p : Series d) (S : Set (Space d)) : Prop :=
  ∀ x ∈ S, p 0 () x = oneMode d () x

def Within (p : Series d) (S : Set (Space d)) : Prop :=
  ∀ x ∉ S, SeqAgreeAt () () x p 0

def Through (p : Series d) (K n : ℕ) : Prop :=
  ∀ i < K, i < n → p i = 0

theorem product_right_zero (K : ℕ) (p : Series d) : productSeq K p 0 = 0 := by
  funext i
  simp only [productSeq,Finset.sum_apply]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
  simp only [pair,Finset.sum_apply,Pi.zero_apply,productTerm_zero_right]
  exact Finset.sum_eq_zero fun j _ => by simp [Toroidal.mono]

theorem Within.mul (hr : Within r S) (p : Series d) (K : ℕ) :
    Within (productSeq K p r) S := by
  intro x hx
  have he : SeqAgreeAt () () x p p := fun _ => EventuallyEq.rfl
  have h := he.product (hr x hx) K
  rw [product_right_zero] at h
  exact h

theorem Within.sub (hp : Within p S) (hq : Within q S) : Within (p-q) S := by
  intro x hx i
  simpa only [Pi.zero_apply,Pi.sub_apply,sub_zero] using (hp x hx i).sub (hq x hx i)

theorem product_first (h : Through q K i) (hi : i < K) (p : Series d) :
    productSeq K p q i = productTerm (p 0) (q i) 0 := by
  simp only [productSeq,Finset.sum_apply]
  have hzero (m n : ℕ) (hm : m+n ≠ i ∨ n ≠ i) : pair K m n (p m) (q n) i = 0 := by
    rw [pair_low _ _ _ _ _ hi]
    split_ifs with hmn
    · rw [h n (by omega) (by omega),productTerm_zero_right]
    · rfl
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · simp [pair_low _ _ _ _ _ hi]
    exact fun n _ hn => hzero 0 n (.inr hn)
  intro m _ hm
  exact Finset.sum_eq_zero fun n _ => hzero m n (by omega)

theorem first_product {a b : Modes Unit (Space d) (lattice d)}
    {x : Space d} (ha : a () x = oneMode d () x) :
    productTerm a b 0 () x = b () x := by
  have hh : productTerm a b 0 () x = productTerm (oneMode d) b 0 () x := by
    funext k
    unfold productTerm
    exact tsum_congr fun l => by simp only [Toroidal.term_zero,Pi.mul_apply,Toroidal.mode,ha]
  rw [hh,oneMode,← mask_eq_product]
  funext k
  simp [mask]

theorem Through.raise (hp : UnitOn p S) (hq : Within q S) (h : Through q K n) :
    Through (q - productSeq K p q) K (n+1) := by
  intro i hi hin
  have he := product_first (q := q) (fun j hj hji => h j hj (by omega)) hi p
  funext j x k
  cases j
  by_cases hx : x ∈ S
  · rw [Pi.sub_apply,he,Pi.sub_apply,Pi.sub_apply,first_product (hp x hx)]
    simp
  · exact ((hq.sub (hq.mul p K)) x hx i).eq k

section
open Toroidal (Operator Offset)
variable {θ : Offset d} {G T : Family (Operator d)}

theorem rep_sub (hp : Represents θ K G p) (hq : Represents θ K T q) :
    Represents θ K (G-T) (p-q) := by
  have h := hp.add (hq.smul (-1))
  have he : (-1:ℝ) • T = -T := by
    funext h
    apply ContinuousLinearMap.ext
    intro v
    change (-1:ℝ) • (T h v) = -T h v
    exact neg_one_smul ℝ _
  rw [he,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg] at h
  exact h

theorem local_step (hp : Represents θ K G p) (hq : Represents θ K T q)
    (hu : UnitOn p S) (hs : Within q S) (hv : Through q K n) (m : ℕ) :
    ∃ r : Series d, Represents θ K ((1-G)^m * T) r ∧ Within r S ∧ Through r K (n+m) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨q,hq,hs,hv⟩
  | succ m ih =>
    obtain ⟨r,hr,hc,ht⟩ := ih
    rw [pow_succ',mul_assoc,sub_mul,one_mul]
    exact ⟨_,rep_sub hr (hp.mul hr),hc.sub (hc.mul _ _),Through.raise hu hc ht⟩

theorem local_power (hp : Represents θ K G p) (hq : Represents θ K T q)
    (hu : UnitOn p S) (hs : Within q S) : Remainder K ((1-G)^K * T) := by
  obtain ⟨r,hr,_,ht⟩ := local_step (n := 0) hp hq hu hs (fun _ _ h => by omega) K
  have he : r = 0 := by
    funext i
    by_cases h : i < K
    · exact ht i h (by omega)
    exact hr.trunc _ (le_of_not_gt h)
  rw [he] at hr
  simpa using hr.error

theorem polar_residual (hp : Represents θ K G p) (hq : Represents θ K T q)
    (hu : UnitOn p S) (hs : Within q S) :
    let N := correction K G
    Remainder K ((1-G*N*N)*T) :=
  residual hp.bounded (local_power hp hq hu hs)

end

end BerryTabor.Polar
