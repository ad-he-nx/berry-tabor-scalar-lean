module

public import BerryTabor.ConcentrationPanelRegular

@[expose] public section


/-!
# One ambient probe for countably many normalized local tests

Choose the local rules by rational cutoff and chart index before
sampling. After sampling one can select any finite family of disjoint
rational boxes, in any combination of charts and orientations.
-/

noncomputable section

namespace BerryTabor.ActionAtlas

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point core)
open Batch (Frame FunctionSpace)
open Batch.Moving (Simultaneous)

variable {H E : Type} [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H]
    [MetricSpace E] [AddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))

def Tested (R : ℚ → ℕ → Jet.Rule (n+2)) (u : H) : Prop :=
  ∀ (m : ℕ) (L : ℚ) (κ : Fin m → ℕ) (F : Fin m → Frame (n+2)) (q : ℚ),
    0 < L → (∀ i, (F i).rational) → (∀ i, core (F i).lo L ⊆ A.O (κ i)) →
    (Pairwise fun i k => κ i = κ k → Disjoint (core (F i).lo L) (core (F k).lo L)) →
    Simultaneous (fun t i => (R q (κ i)).symbol (A.read (κ i) u).val (t*L) ∘ (F i).chart L)

variable [IsTopologicalAddGroup E] [CompleteSpace E] [IsIsometricVAdd E E]

omit [CompleteSpace E] [IsIsometricVAdd E E] in
theorem test (hc : ∀ u, Continuous (shift u)) (R : ℕ → Jet.Rule (n+2))
    {m : ℕ} {L : ℝ} (κ : Fin m → ℕ) (F : Fin m → Frame (n+2))
    (hL : 0 < L) (hin : ∀ i, core (F i).lo L ⊆ A.O (κ i))
    (hd : Pairwise fun i k => κ i = κ k → Disjoint (core (F i).lo L) (core (F k).lo L)) :
    Prevalent shift (fun u =>
      Simultaneous (fun t i => (R (κ i)).symbol (A.read (κ i) u).val (t*L) ∘ (F i).chart L)) := by
  let P := A.panel κ F hL hin (fun _ _ h => hd h)
  let T (i) := (R (κ i)).inFrame (F i) hL
  have he (u) : P.levels T u = fun t i =>
      (R (κ i)).symbol (A.read (κ i) u).val (t*L) ∘ (F i).chart L := by
    funext t i
    exact (R (κ i)).inFrame_symbol (F i) hL _ _
  simp_rw [←he]
  exact P.prevalent T hc

theorem prepared (hc : ∀ u, Continuous (shift u)) (R : ℚ → ℕ → Jet.Rule (n+2)) :
    Prevalent shift (fun u =>
      (∀ j, ∀ᵐ x ∂volume.restrict (A.O j), Jets.Regular (A.read j u).val x) ∧ A.Tested R u) := by
  refine Prevalent.and hc A.add (A.regular_prevalent hc) ?_
  let I := Σ m : ℕ, ℚ × (Fin m → ℕ) × (Fin m → Batch.RationalFrame (n+2))
  let frames := fun z : I => fun i => (z.2.2.2 i).val
  let ok := fun z : I => 0 < z.2.1 ∧
    (∀ i, core (frames z i).lo z.2.1 ⊆ A.O (z.2.2.1 i)) ∧
    (Pairwise fun i k => z.2.2.1 i = z.2.2.1 k →
      Disjoint (core (frames z i).lo z.2.1) (core (frames z k).lo z.2.1))
  have hs (z : {z : I // ok z}) := Prevalent.all hc A.add fun q =>
    A.test hc (R q) z.val.2.2.1 (frames z.val) (L := z.val.2.1)
      (by exact_mod_cast z.property.1) z.property.2.1 z.property.2.2
  obtain ⟨S,hS,hp,hk⟩ := Prevalent.all hc A.add hs
  refine ⟨S,hS,fun u hu => ?_,hk⟩
  intro m L κ F q hL hf hin hd
  let z : I := ⟨m,L,κ,fun i => ⟨F i,hf i⟩⟩
  exact hp u hu ⟨z,hL,hin,hd⟩ q

end BerryTabor.ActionAtlas

