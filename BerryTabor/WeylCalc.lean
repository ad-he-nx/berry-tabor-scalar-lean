module

public import BerryTabor.WeylCoeff
public import BerryTabor.WeylBracket

@[expose] public section


/-! # The finite-order calculus constructed on the Fourier Hilbert space -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}


omit [FiniteDimensional ℝ E] [Fintype J] [DiscreteTopology L] [IsZLattice ℝ L] in
lemma Represents.supports (hp : Represents θ K Q p) :
    ∃ s : ℕ → Finset L, ∀ i, Supported (p i) (s i) ∧ 0 ∈ s i := by
  classical
  choose t ht using fun i => (hp.nice i).finite
  exact ⟨fun i => insert 0 (t i), fun i =>
    ⟨fun k hk => ht i k (mt Finset.mem_insert_of_mem hk),Finset.mem_insert_self _ _⟩⟩

def calculus (θ : ℝ → J → E) (K : ℕ) {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] :
    Calculus (Op J L) (Modes J E L) K where
  ops := ops θ K L
  c := coeff θ K
  comm := by
    intro X Y hx hy
    have hp := coeff_rep hx
    have hr := coeff_rep hy
    obtain ⟨s,hs⟩ := hp.supports
    obtain ⟨t,ht⟩ := hr.supports
    exact ⟨_,hp.bracket hr (fun i => (hs i).1) (fun i => (ht i).1)⟩
  gain := by
    intro X Y m n hx hy hX hY i hi hj
    have hp := coeff_rep hx
    have hr := coeff_rep hy
    obtain ⟨s,hs⟩ := hp.supports
    obtain ⟨t,ht⟩ := hr.supports
    have he := (hp.bracket hr (fun i => (hs i).1) (fun i => (ht i).1)).coeff_eq
    exact (congrFun he i).trans (comm_zero s t hX hY hi hj)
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

end BerryTabor.Toroidal
