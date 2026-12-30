module

public import BerryTabor.ConcentrationManifold
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


/-! # A countable shrinking by relatively compact action balls with null boundary -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d n : ℕ} {X : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}


structure Shrinking (O : Set (Point d)) where
  B : ℕ → Set (Point d)
  opened : ∀ i, IsOpen (B i)
  compact : ∀ i, IsCompact (closure (B i))
  subset : ∀ i, closure (B i) ⊆ O
  null : ∀ i, volume (closure (B i) \ B i) = 0
  cover : O ⊆ ⋃ i, B i

namespace Shrinking
variable {O : Set (Point d)}


theorem exists_shrinking (ho : IsOpen O) : Nonempty (Shrinking O) := by
  by_cases hh : O.Nonempty
  · have : Nonempty O := hh.to_subtype
    choose r hr hs using fun x : O =>
      Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.property)
    obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof O).indexed_countable_subcover
      (fun x : O => Metric.ball x.val (r x)) (fun _ => Metric.isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩)
    refine ⟨fun i => Metric.ball (f i).val (r (f i)),fun _ => Metric.isOpen_ball,
      fun i => ?_,fun i => ?_,fun i => ?_,hf⟩
    · rw [closure_ball _ (hr _).ne']
      exact isCompact_closedBall _ _
    · rw [closure_ball _ (hr _).ne']
      exact hs _
    · have he := frontier_ball (f i).val (hr (f i)).ne'
      rw [frontier,Metric.isOpen_ball.interior_eq] at he
      rw [he]
      exact Measure.addHaar_sphere_of_ne_zero volume _ (hr _).ne'
  rw [not_nonempty_iff_eq_empty.mp hh]
  exact ⟨fun _ => ∅,fun _ => isOpen_empty,fun _ => by simp,fun _ => by simp,
    fun _ => by simp,empty_subset _⟩

def take (ho : IsOpen O) : Shrinking O := (exists_shrinking ho).some

end Shrinking
end BerryTabor
