module

public import BerryTabor.ScalarSymbolAlgebra

@[expose] public section


/-! # Finite sums and equalities for all sufficiently small parameters -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}

namespace UniformSymbol

theorem congr (ha : UniformSymbol r a) (he : a =ᶠ[𝓝[≥] 0] b) : UniformSymbol r b := by
  constructor
  · filter_upwards [ha.smooth,he] with h hh he'
    rwa [← he']
  intro n
  obtain ⟨A,hA,h₁⟩ := ha.estimate n
  refine ⟨A,hA,?_⟩
  filter_upwards [h₁,he] with h hh he'
  have hj : ∀ i y, frequencyJet a h i y = frequencyJet b h i y := by
    intro i y
    unfold frequencyJet coordinates
    rw [he']
  unfold SeminormBound at hh ⊢
  simp_rw [← hj]
  exact hh

theorem constant {u : PhasePoint d → ℂ} (ha : UniformSymbol r (fun _ => u)) :
    HasTemperateGrowth u := ha.smooth.exists.choose_spec

theorem add_sum {ι : Type*} (s : Finset ι) (ha : UniformSymbol r a)
    {A : ι → ℝ → PhasePoint d → ℂ} (hA : ∀ j, UniformSymbol r (A j)) :
    UniformSymbol r (a + ∑ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,add_comm (A j),← add_assoc]
    exact ih.add (hA j)

end UniformSymbol
end BerryTabor.Canonical.Unity
