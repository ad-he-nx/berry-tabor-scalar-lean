module

public import BerryTabor.RapidTrack
public import BerryTabor.RareRapidCompare

@[expose] public section


/-!
# A single rapid local rule for all selected charts

The physical coefficients need agree with the reference rules only as
germs, at the selected point. The reference system has no finiteness
condition on the chart index. No assumption on the *conjugated*
coefficients is used.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.Formal
open Symbol

variable {E J J' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {θ : ℝ → J → E} {K : ℕ} {Q : Family (Op J L)}
    {H : Background J E} {B : Background J' E}
    {freq : J → E → E} (p : Formal J' L)
    (R : WeylRules (calculus (L := L) θ K) H freq) (hquant : R.quantize = basic θ)
    (he : ∀ j x k, inner ℝ k (freq j x) = fderiv ℝ (H j) x k)
    {δ : ℝ} {τ : ℕ} {j : J} {j' : J'} {x : E}

include hquant he

theorem agree_steps (hop : Q ∈ (calculus θ K).ops) (hs : ∀ h, IsSelfAdjoint (Q h))
    (hg : H j =ᶠ[𝓝 x] B j')
    (ha : SeqAgreeAt j j' x (fun i => (calculus θ K).c i Q) (p.val B))
    (hδ : 0 < δ) (hτ : 0 < τ) (m : ℕ) (hm : m < K) :
    SeqAgreeAt j j' x (fun i => (calculus θ K).c i (twist (R.steps Q δ τ m) Q))
      ((p.steps K δ τ m).val B) := by
  let r : Formal J L :=
    ⟨fun _ i => (calculus θ K).c i Q,fun i => ModeRule.constant ((certificate hop).nice i)⟩
  have hh : SeqAgreeAt j j' x (r.val H) (p.val B) := ha
  have hc := hh.steps hg K δ τ m
  have hr := r.coeff_steps R hquant he hop (fun _ => rfl) hs hδ hτ m hm
  rw [funext hr]
  exact hc

/-- The diagonal scalar energy computed by the finite unitary word agrees
with the fixed rule chosen on the reference chart j'. -/
theorem energy_steps {d : ℕ} (e : E ≃L[ℝ] Rare.Box.Point d)
    (hop : Q ∈ (calculus θ K).ops) (hs : ∀ h, IsSelfAdjoint (Q h))
    (h₀ : (calculus θ K).c 0 Q = Symbol.principal H L)
    (hg : H j =ᶠ[𝓝 x] B j')
    (ha : SeqAgreeAt j j' x (fun i => (calculus θ K).c i Q) (p.val B))
    (hδ : 0 < δ) (hτ : 0 < τ) (m : ℕ) (hm : m < K)
    {f : Rare.Box.Point d → ℝ} (hf : B j' =ᶠ[𝓝 x] f ∘ e) (h : ℝ) :
    energy (calculus θ K) (twist (R.steps Q δ τ m) Q) h j x =
      ((p.steps K δ τ m).jet e K j').symbol f h (e x) := by
  have hc := p.agree_steps R hquant he hop hs hg ha hδ hτ m hm
  have hfirst := (R.normalize hop hs h₀ hδ hτ m hm).2.2.1
  rw [energy_formula (calculus θ K) (by omega) hfirst,jet_eq _ e K _ hf,hg.eq_of_nhds]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z : ℂ => h^i * z.re) ((hc i).eq 0)

end BerryTabor.Toroidal.RapidModes.Formal
