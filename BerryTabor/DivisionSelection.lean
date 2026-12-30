module

public import BerryTabor.DivisionCoverSpan
public import BerryTabor.DivisionInitial
public import BerryTabor.UnitySelection

@[expose] public section


/-!
# Automatic principal spanning for calibrated physical patches

No symbolic division or spanning property is postulated. The input
partition, the classical atlas and its measured source identifications
produce representatives of every successive exact error.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport Transport.Rephase Angular
open scoped ContDiff
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}

open Symbol
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {tube : Set (E d) → Set X}
    {H : X → ℝ} {K O : Set (E d)}
    {A : Sources C B tube}

namespace Selection
variable (F : Selection C K O) (L : Operator A P H)

theorem modelSpan : (F.patch L).modelSpan := by
  exact Orbit.span A (R := fun i => (F.parts i).site) (a := fun i => (F.parts i).cut L)
    (α := fun i => (F.parts i).angular) (R' := fun i => (F.parts i).site)
    (b := fun i => (F.parts i).applied L)
    F.opened (fun i => (F.parts i).cut_profile L) (fun _ hx => F.one hx)
    (F.patch L).charts_input (F.patch L).charts_model

theorem sampleSpan :
    Polar.SampleSpan (order d + d) (F.patch L).D (F.patch L).θ
      (F.patch L).physical.sourceMap (F.patch L).physical.imageMap :=
  (F.patch L).span_transfer (F.modelSpan L)

end Selection
end BerryTabor.Canonical.Unity
