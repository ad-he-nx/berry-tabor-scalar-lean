module

public import BerryTabor.RarePolarSupport

@[expose] public section


/-!
# Weyl coefficients of the polar correction and compressed operator

The same finite recursion is used for the operator and its coefficients.
It makes no divisions by a symbol. Local agreement is preserved at every
step; smooth parameter dependence follows from that of the Weyl product.
-/

open Filter Set Topology

noncomputable section

namespace BerryTabor.Polar

open Symbol IntegralActions Toroidal.RapidModes
open Toroidal (Operator Offset Background)

variable {d K : ℕ} {S : Set (Space d)} {p q p' q' : Series d}
    {θ : Offset d} {G C : Family (Operator d)}

def triple (K : ℕ) (g v : Series d) :=
  productSeq K (productSeq K (productSeq K g v) v) v

def normalize (K : ℕ) (g : Series d) : ℕ → Series d
  | 0 => g
  | m+1 => (3/2 : ℝ) • normalize K g m +
      (-(1/2) : ℝ) • triple K g (normalize K g m)

def compress (K : ℕ) (g c : Series d) :=
  productSeq K (productSeq K (normalize K g K) c) (normalize K g K)

theorem normalize_rep (h : Represents θ K G p) (m : ℕ) :
    Represents θ K (correction m G) (normalize K p m) := by
  induction m with
  | zero => rw [correction_zero,normalize]; exact h
  | succ m ih =>
    rw [correction_step,normalize]
    exact (ih.smul _).add ((((h.mul ih).mul ih).mul ih).smul _)

theorem compress_rep (hg : Represents θ K G p) (hc : Represents θ K C q) :
    let N := correction K G
    Represents θ K (N*C*N) (compress K p q) :=
  ((normalize_rep hg K).mul hc).mul (normalize_rep hg K)

theorem normalize_agree {x : Space d} (h : SeqAgreeAt () () x p p') (K m : ℕ) :
    SeqAgreeAt () () x (normalize K p m) (normalize K p' m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have ht := ((h.product ih K).product ih K).product ih K
    rw [normalize,normalize]
    intro i
    exact ((ih i).smul _).add ((ht i).smul _)

theorem compress_agree {x : Space d} (hg : SeqAgreeAt () () x p p')
    (hc : SeqAgreeAt () () x q q') (K : ℕ) :
    SeqAgreeAt () () x (compress K p q) (compress K p' q') :=
  ((normalize_agree hg K K).product hc K).product (normalize_agree hg K K) K

theorem normalize_rule {f : Background Unit (Space d) → Series d}
    (h : SeqRule f) (K m : ℕ) : SeqRule (fun H => normalize K (f H) m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have ht := ((h.productSeq ih K).productSeq ih K).productSeq ih K
    exact (ih.smul (3/2)).add (ht.smul (-(1/2)))

theorem compress_rule {f g : Background Unit (Space d) → Series d}
    (hf : SeqRule f) (hg : SeqRule g) (K : ℕ) :
    SeqRule fun H => compress K (f H) (g H) :=
  ((normalize_rule hf K K).productSeq hg K).productSeq (normalize_rule hf K K) K

def prescription (p q : Recipe d) (K : ℕ) : Recipe d :=
  ⟨fun H => compress K (p.val H) (q.val H),compress_rule p.rule q.rule K⟩

theorem principal_left (hK : 0 < K) {x : Space d}
    (hp : p 0 () x = oneMode d () x) (q : Series d) :
    productSeq K p q 0 () x = q 0 () x := by
  rw [product_first (fun _ _ h => by omega) hK,first_product hp]

theorem principal_right (hK : 0 < K) {x : Space d}
    (hp : p 0 () x = oneMode d () x) (q : Series d) :
    productSeq K q p 0 () x = q 0 () x := by
  rw [product_first (fun _ _ h => by omega) hK,productTerm_zero_comm,first_product hp]

theorem normalize_principal (hK : 0 < K) {x : Space d}
    (hp : p 0 () x = oneMode d () x) (m : ℕ) :
    normalize K p m 0 () x = oneMode d () x := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    have he : triple K p (normalize K p m) 0 () x = oneMode d () x := by
      rw [triple,principal_right hK ih,principal_right hK ih,principal_right hK ih,hp]
    rw [normalize]
    simp only [Pi.add_apply,Pi.smul_apply,ih,he]
    rw [← add_smul]
    norm_num

theorem compress_principal (hK : 0 < K) {x : Space d}
    (hp : p 0 () x = oneMode d () x) (q : Series d) :
    compress K p q 0 () x = q 0 () x := by
  have he := normalize_principal hK hp K
  rw [compress,principal_right hK he,principal_left hK he]

end BerryTabor.Polar
