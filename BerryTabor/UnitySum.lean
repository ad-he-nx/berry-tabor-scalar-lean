module

public import BerryTabor.UnityPair
public import BerryTabor.LocalExactReadings

@[expose] public section


/-!
# The angular partition of an actual Gram decomposition

The finite lists of terms may have unrelated cardinalities. Their
traces sum to the scalar product of the two sums of angular profiles.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}
open MeasureTheory UnitAddTorus Angular
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {U V : Source m d X}
local instance sumMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sumProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Expansion

abbrev Columns (d : ℕ) {M : Type} [MeasurableSpace M] (m : Measure M) :=
  Polar.Map (Angular.Physical d) (Lp ℂ 2 m)

variable {θ : Offset d} {n k : ℕ}

theorem tested_sum {A : Fin n → Columns d m} {B : Fin k → Columns d m}
    {g : Fin n → Angle d × E d → ℂ} {h : Fin k → Angle d × E d → ℂ}
    (H : ∀ i j, Nonempty (Expansion θ D (tested (A i) (B j))
      (fun x => conj (g i x) * h j x))) :
    Nonempty (Expansion θ D (tested (∑ i, A i) (∑ j, B j))
      (fun x => conj (∑ i, g i x) * (∑ j, h j x))) := by
  classical
  let I := Fin n × Fin k
  let F (i : I) := (H i.1 i.2).some
  let S := sum F
  refine ⟨S.change Subset.rfl ?_ ?_⟩
  · intro h _ z w
    simp only [Finset.sum_apply,tested,sum_apply]
    rw [Fintype.sum_prod_type,sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  intro x _ t
  simp only [Finset.sum_apply,map_sum]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

variable {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {K O : Set (E d)} {tube : Set (E d) → Set X}
    (F : Polar.ProductPatch B P K O tube)

theorem readings (H : Expansion F.θ F.D (tested F.inputMap F.inputMap) 1) :
    ∃ R : F.Readings, R.partition := by
  obtain ⟨R⟩ := F.readings
  refine ⟨⟨H.n,R.nc,H.parts,R.c,H.error _,R.energy⟩,fun x hx => ?_⟩
  obtain ⟨o,v,hv,he⟩ := H.angular x hx
  exact ⟨o,v,hv,he⟩

theorem unit (H : Expansion F.θ F.D (tested F.inputMap F.inputMap) 1) :
    ∀ x ∈ F.D, F.physical.gram.symbol 0 () x = modes (1 : E d → Angle d → ℝ) () x := by
  obtain ⟨R,hR⟩ := readings F H
  exact R.unit hR

end Expansion
end BerryTabor.Canonical.Unity
