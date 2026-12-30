module

public import BerryTabor.RareWaveRule
public import BerryTabor.WeylBracket

@[expose] public section


/-!
# Local symbol sequences with a common finite list of angular modes

Support sets may vary with the order but are uniform over all principal
Hamiltonians. Larger sets give exactly the same products. These two facts
allow a normal form to use fixed smooth rules even when the effective
Fourier support happens to shrink at a particular Hamiltonian.
-/

open Filter Set Topology
open scoped ContDiff Classical

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Background J E → Modes J E L}

structure ModeRule (a : Background J E → Modes J E L) : Prop where
  localModes : LocalModes a
  finite : ∃ s, ∀ H, Supported (a H) s

namespace ModeRule

def support (ha : ModeRule a) : Finset L := insert 0 ha.finite.choose

lemma supported (ha : ModeRule a) (H : Background J E) :
    Supported (a H) ha.support :=
  fun k hk => ha.finite.choose_spec H k (fun h => hk (Finset.mem_insert_of_mem h))

lemma zero_mem_support (ha : ModeRule a) : 0 ∈ ha.support := Finset.mem_insert_self _ _

theorem zero : ModeRule (0 : Background J E → Modes J E L) :=
  ⟨LocalModes.zero,∅,fun _ _ _ => rfl⟩

theorem constant {u : Modes J E L} (hu : Nice u) : ModeRule (fun _ : Background J E => u) := by
  obtain ⟨s,hs⟩ := hu.finite
  exact ⟨fun k => Local.constant (hu.good k).smooth,s,fun _ => hs⟩

theorem add (ha : ModeRule a) (hb : ModeRule b) : ModeRule (a+b) := by
  refine ⟨ha.localModes.add hb.localModes,ha.support ∪ hb.support,?_⟩
  intro H k hk
  rw [Finset.mem_union,not_or] at hk
  rw [Pi.add_apply,mode_add,ha.supported H k hk.1,hb.supported H k hk.2,add_zero]

theorem smul (ha : ModeRule a) (c : ℝ) : ModeRule (c • a) := by
  refine ⟨ha.localModes.smul c,ha.support,?_⟩
  intro H k hk
  rw [Pi.smul_apply,mode_smul,ha.supported H k hk,smul_zero]

theorem neg (ha : ModeRule a) : ModeRule (-a) := by simpa using ha.smul (-1)

theorem sub (ha : ModeRule a) (hb : ModeRule b) : ModeRule (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {v : ι → Background J E → Modes J E L}
    (hv : ∀ i ∈ s, ModeRule (v i)) : ModeRule (fun H => ∑ i ∈ s, v i H) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add (ih fun _ hj => hv _ (Finset.mem_insert_of_mem hj))

theorem productTerm (ha : ModeRule a) (hb : ModeRule b) (s t : Finset L) (i : ℕ) :
    ModeRule (fun H => productTerm s t (a H) (b H) i) :=
  ⟨ha.localModes.productTerm hb.localModes s t i,_,fun H => productTerm_supported s t (a H) (b H) i⟩

section Inner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Submodule ℤ V} {u : Background J V → Modes J V M}
    {freq : Background J V → J → V → V}

theorem principal (M : Submodule ℤ V) :
    ModeRule (fun H : Background J V => Symbol.principal H M) := by
  refine ⟨LocalModes.principal M,{0},?_⟩
  intro H k hk
  have hn : (k : V) ≠ 0 := fun h => hk (Finset.mem_singleton.mpr (Subtype.ext h))
  funext j x
  simp [mode,Symbol.principal,hn]

theorem multiplier (hu : ModeRule u) (hf : Local freq) (δ : ℝ) (τ : ℕ) :
    ModeRule (fun H => Symbol.multiplier (freq H) δ τ (u H)) := by
  refine ⟨hu.localModes.multiplier hf δ τ,hu.support,?_⟩
  intro H k hk
  funext j x
  have hz : u H j x k = 0 := congrFun (congrFun (hu.supported H k hk) j) x
  simp [mode,Symbol.multiplier,hz,Matching.generator]

end Inner
end ModeRule

def SeqRule (p : Background J E → ℕ → Modes J E L) : Prop :=
  ∀ i, ModeRule (fun H => p H i)

namespace SeqRule

variable {p r : Background J E → ℕ → Modes J E L}

def support (hp : SeqRule p) (i : ℕ) : Finset L := (hp i).support

lemma supported (hp : SeqRule p) (H : Background J E) (i : ℕ) :
    Supported (p H i) (hp.support i) := (hp i).supported H

lemma zero_mem_support (hp : SeqRule p) (i : ℕ) : 0 ∈ hp.support i :=
  (hp i).zero_mem_support

theorem zero : SeqRule (0 : Background J E → ℕ → Modes J E L) := fun _ => ModeRule.zero

theorem add (hp : SeqRule p) (hr : SeqRule r) : SeqRule (p+r) :=
  fun i => (hp i).add (hr i)

theorem sub (hp : SeqRule p) (hr : SeqRule r) : SeqRule (p-r) :=
  fun i => (hp i).sub (hr i)

theorem smul (hp : SeqRule p) (c : ℝ) : SeqRule (c • p) :=
  fun i => (hp i).smul c

theorem sum {ι : Type*} (s : Finset ι) {v : ι → Background J E → ℕ → Modes J E L}
    (hv : ∀ i ∈ s, SeqRule (v i)) : SeqRule (fun H => ∑ i ∈ s, v i H) := by
  intro i
  simp only [Finset.sum_apply]
  exact ModeRule.sum s (v := fun j H => v j H i) fun j hj => hv j hj i

theorem mono (ha : ModeRule a) (K m : ℕ) :
    SeqRule (fun H => Toroidal.mono K m (a H)) := by
  intro i
  by_cases hi : i = m ∧ i < K
  · simp only [Toroidal.mono,ite_eq_left hi]; exact ha
  · simp only [Toroidal.mono,ite_eq_right hi]; exact ModeRule.zero

theorem pair (ha : ModeRule a) (hb : ModeRule b) (s t : Finset L) (K m n : ℕ) :
    SeqRule (fun H => Toroidal.pair s t K m n (a H) (b H)) :=
  sum (Finset.range K) (v := fun i H => Toroidal.mono K (m+n+i)
    (productTerm s t (a H) (b H) i)) fun i _ => mono (ha.productTerm hb s t i) _ _

theorem productSeq (hp : SeqRule p) (hr : SeqRule r) (s t : ℕ → Finset L) (K : ℕ) :
    SeqRule (fun H => Toroidal.productSeq s t K (p H) (r H)) :=
  sum (Finset.range K) (v := fun i H => ∑ j ∈ Finset.range K,
    Toroidal.pair (s i) (t j) K i j (p H i) (r H j)) fun i _ =>
      sum (Finset.range K) (v := fun j H =>
        Toroidal.pair (s i) (t j) K i j (p H i) (r H j)) fun j _ =>
          pair (hp i) (hr j) _ _ _ _ _

theorem commSeq (hp : SeqRule p) (hr : SeqRule r) (s t : ℕ → Finset L) (K : ℕ) :
    SeqRule (fun H => Toroidal.commSeq s t K (p H) (r H)) :=
  (hp.productSeq hr s t K).sub (hr.productSeq hp t s K)

end SeqRule

lemma productSeq_independent {p r : ℕ → Modes J E L} {s t u v : ℕ → Finset L}
    (hs : ∀ i, Supported (p i) (s i)) (ht : ∀ i, Supported (r i) (t i))
    (hu : ∀ i, Supported (p i) (u i)) (hv : ∀ i, Supported (r i) (v i)) (K : ℕ) :
    productSeq s t K p r = productSeq u v K p r := by
  unfold productSeq pair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [productTerm_independent (hs i) (ht j) (hu i) (hv j)]

lemma commSeq_independent {p r : ℕ → Modes J E L} {s t u v : ℕ → Finset L}
    (hs : ∀ i, Supported (p i) (s i)) (ht : ∀ i, Supported (r i) (t i))
    (hu : ∀ i, Supported (p i) (u i)) (hv : ∀ i, Supported (r i) (v i)) (K : ℕ) :
    commSeq s t K p r = commSeq u v K p r := by
  rw [commSeq,commSeq,productSeq_independent hs ht hu hv,productSeq_independent ht hs hv hu]

end BerryTabor.Toroidal
