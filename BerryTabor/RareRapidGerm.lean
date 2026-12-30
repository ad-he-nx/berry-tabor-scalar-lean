module

public import BerryTabor.RareWaveGerm
public import BerryTabor.RapidTerms

@[expose] public section


/-!
# Local equality of angular series over two charts

Agreement is on a single action neighborhood for all harmonics. At
each point of a smaller neighborhood this implies equality of the
two input germs at every mode. The Weyl product coefficients therefore
agree term by term, with no truncation of the Fourier series.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J J' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : J} {j' : J'} {x : E}
    {L : Submodule ℤ E} {a b : Modes J E L} {a' b' : Modes J' E L}

def AgreeAt (j : J) (j' : J') (x : E) (a : Modes J E L) (a' : Modes J' E L) : Prop :=
  a j =ᶠ[𝓝 x] a' j'

namespace AgreeAt

section
omit [NormedSpace ℝ E]

theorem eq (ha : AgreeAt j j' x a a') (k : L) : a j x k = a' j' x k :=
  congrFun (EventuallyEq.eq_of_nhds ha) k

theorem at_mode (ha : AgreeAt j j' x a a') (k : L) : mode a k j =ᶠ[𝓝 x] mode a' k j' :=
  EventuallyEq.fun_comp ha (fun f => f k)

theorem zero : AgreeAt j j' x (0 : Modes J E L) (0 : Modes J' E L) :=
  EventuallyEq.rfl

theorem add (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b') :
    AgreeAt j j' x (a+b) (a'+b') := EventuallyEq.add ha hb

theorem sub (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b') :
    AgreeAt j j' x (a-b) (a'-b') := EventuallyEq.sub ha hb

theorem smul (ha : AgreeAt j j' x a a') (c : ℝ) :
    AgreeAt j j' x (c • a) (c • a') := EventuallyEq.fun_comp ha (c • ·)

theorem sum {ι : Type*} (s : Finset ι) {p : ι → Modes J E L} {q : ι → Modes J' E L}
    (h : ∀ i ∈ s, AgreeAt j j' x (p i) (q i)) :
    AgreeAt j j' x (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end

theorem productTerm (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b') (i : ℕ) :
    AgreeAt j j' x (productTerm a b i) (productTerm a' b' i) := by
  show ∀ᶠ y in 𝓝 x, RapidModes.productTerm a b i j y = RapidModes.productTerm a' b' i j' y
  filter_upwards [eventually_eventually_nhds.mpr ha,eventually_eventually_nhds.mpr hb]
    with y hy hy'
  funext k
  exact tsum_congr fun l => (term_germ (at_mode hy l) (at_mode hy' (k-l)) _ _ _).eq_of_nhds

section Inner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Submodule ℤ V} {u : Modes J V M} {u' : Modes J' V M} {y : V}
    {freq : J → V → V} {freq' : J' → V → V}
    {H : Background J V} {H' : Background J' V}

lemma multiplier (hu : AgreeAt j j' y u u') (he : freq j =ᶠ[𝓝 y] freq' j') (δ : ℝ) (τ : ℕ) :
    AgreeAt j j' y (Symbol.multiplier freq δ τ u) (Symbol.multiplier freq' δ τ u') := by
  unfold AgreeAt at *
  filter_upwards [hu,he] with z hz hξ
  funext k
  simp only [Symbol.multiplier,divisor,hξ,hz]

end Inner
end AgreeAt

def SeqAgreeAt (j : J) (j' : J') (x : E)
    (p : ℕ → Modes J E L) (p' : ℕ → Modes J' E L) : Prop :=
  ∀ i, AgreeAt j j' x (p i) (p' i)

namespace SeqAgreeAt

section
omit [NormedSpace ℝ E]

theorem sum {ι : Type*} (s : Finset ι) {p : ι → ℕ → Modes J E L} {q : ι → ℕ → Modes J' E L}
    (h : ∀ i ∈ s, SeqAgreeAt j j' x (p i) (q i)) :
    SeqAgreeAt j j' x (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro i
  rw [Finset.sum_apply,Finset.sum_apply]
  exact AgreeAt.sum s fun _ ht => h _ ht i

theorem mono (ha : AgreeAt j j' x a a') (K m : ℕ) :
    SeqAgreeAt j j' x (Toroidal.mono K m a) (Toroidal.mono K m a') := by
  intro i
  unfold Toroidal.mono
  split
  · exact ha
  · exact AgreeAt.zero

end

theorem pair (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b') (K m n : ℕ) :
    SeqAgreeAt j j' x (RapidModes.pair K m n a b) (RapidModes.pair K m n a' b') := by
  unfold RapidModes.pair
  exact sum _ fun i _ => mono (ha.productTerm hb i) _ _

theorem product {p r : ℕ → Modes J E L} {p' r' : ℕ → Modes J' E L}
    (hp : SeqAgreeAt j j' x p p') (hr : SeqAgreeAt j j' x r r') (K : ℕ) :
    SeqAgreeAt j j' x (productSeq K p r) (productSeq K p' r') := by
  unfold productSeq
  exact sum _ fun m _ => sum _ fun n _ => pair (hp m) (hr n) K m n

end SeqAgreeAt
end BerryTabor.Toroidal.RapidModes
