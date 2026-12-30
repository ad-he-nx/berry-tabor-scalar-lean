module

public import BerryTabor.RareWaveGerm

@[expose] public section


/-!
# Chart independence of the finite normal form

An auxiliary extension may differ away from the evaluation point and use
a different index set of charts. The corrected coefficients agree wherever
the original coefficients and the principal Hamiltonians agree as germs.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

variable {E J J' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : J} {j' : J'} {x : E}
    {L : Submodule ℤ E} {a b : Modes J E L} {a' b' : Modes J' E L}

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

theorem pair (ha : AgreeAt j j' x a a') (hb : AgreeAt j j' x b b')
    {s t s' t' : Finset L} (hs : Supported a s) (ht : Supported b t)
    (hs' : Supported a' s') (ht' : Supported b' t') (K m n : ℕ) :
    SeqAgreeAt j j' x (Toroidal.pair s t K m n a b) (Toroidal.pair s' t' K m n a' b') := by
  unfold Toroidal.pair
  exact sum _ fun i _ => mono (ha.productTerm hb hs ht hs' ht' i) _ _

variable {p r : Formal J L} {p' r' : Formal J' L}
    {H : Background J E} {H' : Background J' E}

theorem product (hp : SeqAgreeAt j j' x (p.val H) (p'.val H'))
    (hr : SeqAgreeAt j j' x (r.val H) (r'.val H')) (K : ℕ) :
    SeqAgreeAt j j' x (productSeq p.rule.support r.rule.support K (p.val H) (r.val H))
      (productSeq p'.rule.support r'.rule.support K (p'.val H') (r'.val H')) := by
  unfold productSeq
  exact sum _ fun m _ => sum _ fun n _ => pair (hp m) (hr n)
    (p.rule.supported H m) (r.rule.supported H n)
    (p'.rule.supported H' m) (r'.rule.supported H' n) K m n

theorem comm (hp : SeqAgreeAt j j' x (p.val H) (p'.val H'))
    (hr : SeqAgreeAt j j' x (r.val H) (r'.val H')) (K : ℕ) :
    SeqAgreeAt j j' x ((p.comm r K).val H) ((p'.comm r' K).val H') :=
  fun i => (hp.product hr K i).sub (hr.product hp K i)

theorem nested (hp : SeqAgreeAt j j' x (p.val H) (p'.val H'))
    (hr : SeqAgreeAt j j' x (r.val H) (r'.val H')) (K i : ℕ) :
    SeqAgreeAt j j' x ((p.nested r K i).val H) ((p'.nested r' K i).val H') := by
  induction i with
  | zero => exact hr
  | succ i ih => exact hp.comm ih K

theorem conjugate (hp : SeqAgreeAt j j' x (p.val H) (p'.val H'))
    (hr : SeqAgreeAt j j' x (r.val H) (r'.val H')) (K : ℕ) :
    SeqAgreeAt j j' x ((p.conjugate r K).val H) ((p'.conjugate r' K).val H') := by
  simp only [Formal.conjugate]
  exact sum _ fun i _ n => (hp.nested hr K i n).smul _

section Inner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {M : Submodule ℤ V} {q : Formal J M} {q' : Formal J' M} {y : V}
    {A : Background J V} {A' : Background J' V}

theorem generator (hq : SeqAgreeAt j j' y (q.val A) (q'.val A'))
    (he : A j =ᶠ[𝓝 y] A' j') (K : ℕ) (δ : ℝ) (τ m : ℕ) :
    SeqAgreeAt j j' y ((q.generator K δ τ m).val A) ((q'.generator K δ τ m).val A') :=
  mono ((hq (m+1)).multiplier (AgreeAt.frequencies he) δ τ) K m

theorem steps (hq : SeqAgreeAt j j' y (q.val A) (q'.val A'))
    (he : A j =ᶠ[𝓝 y] A' j') (K : ℕ) (δ : ℝ) (τ m : ℕ) :
    SeqAgreeAt j j' y ((q.steps K δ τ m).val A) ((q'.steps K δ τ m).val A') := by
  induction m with
  | zero => exact hq
  | succ m ih => exact (ih.generator he K δ τ m).conjugate ih K

end Inner
end SeqAgreeAt

end BerryTabor.Toroidal
