module

public import BerryTabor.RareRapidGerm
public import BerryTabor.RapidFormal

@[expose] public section


/-!
# Chart independence for the full angular normal form

The coefficient recursion preserves agreement on any fixed pair of
action germs, including between systems with different chart labels.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.SeqAgreeAt
open Symbol

variable {E J J' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : J} {j' : J'} {x : E} {L : Submodule ℤ E}
    {p r : Formal J L} {p' r' : Formal J' L}
    {H : Background J E} {H' : Background J' E}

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
  mono ((hq (m+1)).multiplier (Toroidal.AgreeAt.frequencies he) δ τ) K m

theorem steps (hq : SeqAgreeAt j j' y (q.val A) (q'.val A'))
    (he : A j =ᶠ[𝓝 y] A' j') (K : ℕ) (δ : ℝ) (τ m : ℕ) :
    SeqAgreeAt j j' y ((q.steps K δ τ m).val A) ((q'.steps K δ τ m).val A') := by
  induction m with
  | zero => exact hq
  | succ m ih => exact (ih.generator he K δ τ m).conjugate ih K

end Inner
end BerryTabor.Toroidal.RapidModes.SeqAgreeAt
