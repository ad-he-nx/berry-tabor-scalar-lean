module

public import BerryTabor.ConcentrationComplete
public import BerryTabor.ConcentrationPanelTests

@[expose] public section


/-!
# Disjoint domains on a common Euclidean action base

This action atlas has no abstract extension axiom. Every local variation
is itself a global smooth variation vanishing outside its compact support.
The space of all probes can be restricted to any prescribed region W.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point core)
open Batch (Frame FunctionSpace)

variable {d n : ℕ} {W : Set (Point d)} {O : ℕ → Set (Point d)}

def includeSupport {K : Set (Point d)} (h : K ⊆ W) (v : supported K) : supported W :=
  ⟨v.val,fun x hx => v.property x fun hx' => hx (h hx')⟩

def actions (ho : ∀ j, IsOpen (O j)) (hw : ∀ j, O j ⊆ W)
    (hd : Pairwise fun i j => Disjoint (O i) (O j)) :
    ActionAtlas (shiftOn W) d where
  O := O
  opened := ho
  read _ := id
  obs _ := measurable_id
  add u v w := variation_eq (add_assoc u.val v.val.val w.val.val).symm
  lift j _ _ hk := includeSupport (hk.trans (hw j))
  cont _ _ _ _ := continuous_subtype_val.subtype_mk _
  zero _ _ _ _ := rfl
  same _ _ _ _ _ _ _ _ := rfl
  other j K _ hk v u i hi x hx := by
    change u.val x + v.val.val x = u.val x
    rw [v.property x (fun h => Set.disjoint_left.mp (hd hi) hx (hk h)),add_zero]

variable {U : Set (Point (n+2))} {V : ℕ → Set (Point (n+2))}

theorem actions_prepared (ho : ∀ j, IsOpen (V j)) (hw : ∀ j, V j ⊆ U)
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) (R : ℚ → ℕ → Jet.Rule (n+2)) :
    Prevalent (shiftOn U) (fun u =>
      (∀ j, ∀ᵐ x ∂volume.restrict (V j), Jets.Regular u.val x) ∧ (actions ho hw hd).Tested R u) :=
  (actions ho hw hd).prepared (fun u => (translate_continuous u).comp continuous_subtype_val) R

end BerryTabor.Cube

