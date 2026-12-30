module

public import BerryTabor.RareWaveSequence

@[expose] public section


/-!
# The finite Weyl normal form as a sequence of local rules

The support of each coefficient is fixed before a background is chosen.
The recursion is on symbols alone and is defined for all backgrounds.
In particular no nonresonance hypothesis enters its definition.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal
open Symbol

structure Formal (J : Type) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) where
  val : Background J E → ℕ → Modes J E L
  rule : SeqRule val

namespace Formal

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} (p r : Formal J L)

def comm (K : ℕ) : Formal J L :=
  ⟨fun H => commSeq p.rule.support r.rule.support K (p.val H) (r.val H),
    p.rule.commSeq r.rule _ _ K⟩

def nested (K : ℕ) : ℕ → Formal J L
  | 0 => r
  | j+1 => p.comm (nested K j) K

def conjugate (K : ℕ) : Formal J L :=
  ⟨fun H => ∑ j ∈ Finset.range (K+1),
     (j.factorial:ℝ)⁻¹ • (p.nested r K j).val H,
    SeqRule.sum (Finset.range (K+1)) (v := fun j H =>
      (j.factorial:ℝ)⁻¹ • (p.nested r K j).val H)
      (fun j _ => (p.nested r K j).rule.smul _)⟩

/-- The diagonal rule ignores the constant term of the sequence, since the
leading Hamiltonian is supplied as the argument of the resulting rule. -/
def jet {d : ℕ} (e : E ≃L[ℝ] Rare.Box.Point d) (K : ℕ) (j : J) : Jet.Rule d :=
  diagonalRule e K (fun i H => p.val H i) (fun i _ => (p.rule i).localModes) j

theorem jet_eq {d : ℕ} (e : E ≃L[ℝ] Rare.Box.Point d) (K : ℕ) (j : J)
    {A : Background J E} {f : Rare.Box.Point d → ℝ} {x : E}
    (he : A j =ᶠ[𝓝 x] f ∘ e) (h : ℝ) :
    (p.jet e K j).symbol f h (e x) =
      A j x + ∑ i ∈ Finset.Ico 1 K, h^i * (p.val A i j x 0).re :=
  diagonalRule_eq e K _ _ j he h

section Inner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {M : Submodule ℤ V} (u : Formal J M)

def generator (K : ℕ) (δ : ℝ) (τ m : ℕ) : Formal J M :=
  ⟨fun H => mono K m (multiplier (frequencies H) δ τ (u.val H (m+1))),
    SeqRule.mono ((u.rule (m+1)).multiplier Local.frequencies δ τ) _ _⟩

def advance (K : ℕ) (δ : ℝ) (τ m : ℕ) : Formal J M :=
  (u.generator K δ τ m).conjugate u K

def steps (K : ℕ) (δ : ℝ) (τ : ℕ) : ℕ → Formal J M
  | 0 => u
  | m+1 => (steps K δ τ m).advance K δ τ m

end Inner
end Formal
end BerryTabor.Toroidal
