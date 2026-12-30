module

public import BerryTabor.JetFamily
public import BerryTabor.UnitySymbols

@[expose] public section


/-! # Chartwise locality implies a common pair of model symbols

All symbol derivatives in the hypothesis are taken in physical coordinates.
There is no angular Fourier data or oscillatory operator in the locality test.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)

namespace ChartSymbols
variable (Z : ChartSymbols P Q H) (A : ActionCoordinates P D)

def Local (O : Set (E d)) (k : ℕ) :=
  ∀ (i : I) (ρ : Plane.Cut (E d)), tsupport ρ.val ⊆ (P.chart i).e.target →
    ∃ B : Models (Z.formula i ρ) k, ∀ t (e : E d → ℝ), Leaves A.tube O (H t) e →
      ∀ x ∈ O, ∀ w : E d × E d, w.1 ∈ (P.chart i).e.target → P.physical i w ∈ A.tube {x} →
        Flat (2*(2*forwardOrder d))
          ((B.model (jet k (fun _ => e) () x)).val - (Z.formula i ρ t).val) (0,w)

variable [Fintype J] [CompactSpace M] [NeZero d] (R : Rack P J)

theorem jets (h : Z.Local A O k) : Nonempty ((Z.family R A).Jets O k) := by
  choose B hB using h
  exact ⟨{
    maps := fun i ρ hi => B (R.cover.label i) ρ (fun _ hρ => (hi hρ).1)
    localRule := fun i ρ hi t e he x hx w hw =>
      hB (R.cover.label i) ρ (fun _ hρ => (hi hρ).1) t e he x hx w hw.1 }⟩

theorem uniform [Nonempty T] (ho : IsOpen O) (h : Z.Local A O k)
    (F : Selection (A.configured R) O O) :
    ∃ g : OpenPrescription O 0, ∃ p : OpenPrescription O k, ∀ t (e : E d → ℝ),
      Leaves A.tube O (H t) e →
        (F.patch ((Z.family R A).op t)).physical.Checks e g p := by
  obtain ⟨L⟩ := Z.jets A R h
  obtain ⟨u⟩ := ‹Nonempty T›
  exact ⟨_,_,fun t _ he => Quantization.Jets.checks F ho t u L he⟩

end ChartSymbols
end BerryTabor.Canonical.Unity
