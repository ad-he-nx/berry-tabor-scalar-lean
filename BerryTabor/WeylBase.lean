module

public import BerryTabor.ModeLinear
public import BerryTabor.MatchingWaveSingle

@[expose] public section


/-! # Finite Weyl expansions with an operator norm remainder -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology

abbrev Op (J Λ : Type) := F J Λ →L[ℂ] F J Λ

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} (θ : ℝ → J → E)

def quant (h : ℝ) (a : Modes J E L) : Op J L :=
  ∑' k : L, wave θ h k (mode a k)

def expand (K : ℕ) (p : ℕ → Modes J E L) : Family (Op J L) :=
  fun h => ∑ i ∈ Finset.range K, (h^i) • quant θ h (p i)

structure Represents (K : ℕ) (Q : Family (Op J L)) (p : ℕ → Modes J E L) : Prop where
  nice : ∀ i, Nice (p i)
  trunc : ∀ i, K ≤ i → p i = 0
  error : Remainder K (Q - expand θ K p)

theorem Good.bounded [Fintype J] {f : J → E → ℂ} (hf : Good f) : Bounded f := by
  obtain ⟨C,_,hb⟩ := hf.bound
  exact ⟨C,hb⟩

end BerryTabor.Toroidal
