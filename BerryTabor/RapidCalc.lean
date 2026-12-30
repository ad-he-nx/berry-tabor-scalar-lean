module

public import BerryTabor.RapidMultiply

@[expose] public section



/-! # The finite-order calculus constructed on the Fourier Hilbert space -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}


def calculus (θ : ℝ → J → E) (K : ℕ) {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] :
    Calculus (Op J L) (Modes J E L) K where
  ops := ops θ K L
  c := coeff θ K
  comm := by
    intro X Y hx hy
    have hp := coeff_rep hx
    have hr := coeff_rep hy
    exact ⟨_,hp.bracket hr⟩
  gain := by
    intro X Y m n hx hy hX hY i hi hj
    have hp := coeff_rep hx
    have hr := coeff_rep hy
    have he := (hp.bracket hr).coeff_eq
    exact (congrFun he i).trans (comm_zero hX hY hi hj)
  bound := by
    intro X hx hv
    have h := coeff_rep hx
    have hh : (fun i => coeff θ K i X) = 0 := by
      funext i
      by_cases hi : i < K
      · exact hv i hi hi
      · exact h.trunc i (le_of_not_gt hi)
    rw [hh] at h
    simpa using h.error
  negligible := by
    intro X hx
    have h := Represents.of_error θ hx
    exact ⟨⟨_,h⟩,fun i _ _ => congrFun h.coeff_eq i⟩

theorem certificate (h : Q ∈ (calculus θ K).ops) :
    Represents θ K Q (fun i => (calculus θ K).c i Q) := coeff_rep h

end BerryTabor.Toroidal.RapidModes
