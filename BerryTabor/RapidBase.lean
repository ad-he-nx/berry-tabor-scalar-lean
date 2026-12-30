module

public import BerryTabor.RareRapidCore
public import BerryTabor.ConcentrationWave

@[expose] public section


/-! # A common compact action support for the angular series -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Set Symbol

variable {E J Λ : Type} [NormedAddCommGroup E]
    {a b : Modes J E Λ}

namespace Uniform

theorem of_nice [NormedSpace ℝ E] (ha : Nice a) : Uniform a := by
  intro j
  obtain ⟨s,hs⟩ := ha.finite
  refine ⟨⋃ k ∈ s, tsupport (mode a k j),
    s.finite_toSet.isCompact_biUnion (fun k _ => (ha.good k).compact j),fun k x hx => ?_⟩
  change mode a k j x = 0
  by_cases hk : k ∈ s
  · exact image_eq_zero_of_notMem_tsupport (fun h => hx (mem_iUnion₂_of_mem hk h))
  rw [hs k hk]
  rfl

theorem zero : Uniform (0 : Modes J E Λ) :=
  fun _ => ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

theorem add (ha : Uniform a) (hb : Uniform b) : Uniform (a+b) := by
  intro j
  obtain ⟨A,hA,h⟩ := ha j
  obtain ⟨B,hB,g⟩ := hb j
  refine ⟨A ∪ B,hA.union hB,fun k x hx => ?_⟩
  simp [h k x (mt Or.inl hx),g k x (mt Or.inr hx)]

theorem smul (ha : Uniform a) (r : ℝ) : Uniform (r • a) := by
  intro j
  obtain ⟨A,hA,h⟩ := ha j
  exact ⟨A,hA,fun k x hx => by simp [h k x hx]⟩


theorem neg (ha : Uniform a) : Uniform (-a) := by simpa using ha.smul (-1)

theorem sub (ha : Uniform a) (hb : Uniform b) : Uniform (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Modes J E Λ}
    (h : ∀ i ∈ s, Uniform (f i)) : Uniform (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem adj {L : Submodule ℤ E} {a : Modes J E L} (ha : Uniform a) : Uniform (Toroidal.adj a) := by
  intro j
  obtain ⟨A,hA,h⟩ := ha j
  exact ⟨A,hA,fun k x hx => by simp [Toroidal.adj,h (-k) x hx]⟩

theorem multiplier [InnerProductSpace ℝ E] {L : Submodule ℤ E} {u : Modes J E L}
    (ha : Uniform u) (freq : J → E → E) (δ : ℝ) (τ : ℕ) :
    Uniform (Symbol.multiplier freq δ τ u) := by
  intro j
  obtain ⟨A,hA,h⟩ := ha j
  refine ⟨A,hA,fun k x hx => ?_⟩
  simp [Symbol.multiplier,h k x hx, Matching.generator]

end Uniform
end BerryTabor.Toroidal.RapidModes
