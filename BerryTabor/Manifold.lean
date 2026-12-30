module

public import BerryTabor.Prediction
public import BerryTabor.FoliationRegular
public import BerryTabor.RareRapidClassicalLaw

@[expose] public section


/-! # The general phase-space theorem relative to analytic input in the original charts -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace ActionPartition
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d : ℕ} {ι T : Type*} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {W : Set X} {μ : Measure X} {ν : Measure T}

namespace ActionProducts
open Toroidal

variable [T2Space X] [CompactSpace T] [IsProbabilityMeasure ν] [Nonempty ι]
    [IsLocallyFiniteMeasure μ] {n : ℕ} (A : ActionProducts μ ν W ι b (n+2)) {k : ι → ℕ}
    (p : ∀ j, Angular.Prescription (n+2) (k j))
    (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The product charts can overlap, with a different lower order prescription in each.
The analytic hypotheses are explicit at ClassicalInputs. -/
theorem poisson (ho : ∀ i, IsOpenMap (A.chart i)) (ha : A.foliation.Affine) :
    Prevalent A.foliation.atlas.shift (fun u =>
      A.foliation.Nondegenerate u ∧
      ((∀ t, IsCompact (A.energy u ⁻¹' Iic t)) → ∀ P : ℝ → Y →ₗ.[ℂ] Y,
        A.foliation.ClassicalInputs p u P → Prediction μ W (A.energy u) P (n+2))) := by
  obtain ⟨D,hD,hp,hk⟩ := A.foliation.classical_poisson p Y
  refine ⟨D,hD,fun u hu => ⟨A.foliation.nondegenerate ha (hp u hu).1,?_⟩,hk⟩

  intro hf P hP
  obtain ⟨hr,hl,hor⟩ := (hp u hu).2 P hP
  exact prediction_of_law (A.window u ho hf)
    (fun a c V hw => (hl a c V hw).choose) hr hor

end ActionProducts
end BerryTabor
