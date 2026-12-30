module

public import BerryTabor.UnityCollars
public import BerryTabor.JetChart

@[expose] public section


/-! # Locality of complete symbols cut into a spatial collar -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

open Calibration Maslov Maslov.Geometry IntegralActions
open Rare.Box (Label)
open scoped RealInnerProductSpace
variable {P : CotangentAtlas m d X I} {D : Set (E d)}
open Polar (forwardOrder loss)
variable [BorelSpace M] {T : Type*}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}

open Angular Division
variable {k : ℕ} {O : Set (E d)}


namespace ChartCollars
variable (Z : ChartCollars P Q H) (A : ActionCoordinates P D)

def Local (O : Set (E d)) (k : ℕ) :=
  ∀ W, ∃ B : Models (Z.formula W) k, ∀ t (e : E d → ℝ), Leaves A.tube O (H t) e →
      ∀ x ∈ O, ∀ w : E d × E d, w.1 ∈ W.O → P.physical W.i w ∈ A.tube {x} →
        Flat (2*(2*forwardOrder d))
          ((B.model (jet k (fun _ => e) () x)).val - (Z.formula W t).val) (0,w)

variable [Fintype J] [CompactSpace M] [NeZero d] (R : Rack P J)

theorem jets (h : Z.Local A O k) : Nonempty ((Z.family R A).Jets O k) := by
  choose B hB using h
  exact ⟨{
    maps := fun i ρ hi => B (R.window i ρ hi)
    localRule := fun i ρ hi => hB (R.window i ρ hi) }⟩

theorem uniform [Nonempty T] (ho : IsOpen O) (h : Z.Local A O k)
    (F : Selection (A.configured R) O O) :
    ∃ g : OpenPrescription O 0, ∃ p : OpenPrescription O k, ∀ t (e : E d → ℝ),
      Leaves A.tube O (H t) e →
        (F.patch ((Z.family R A).op t)).physical.Checks e g p := by
  obtain ⟨L⟩ := Z.jets A R h
  obtain ⟨u⟩ := ‹Nonempty T›
  exact ⟨_,_,fun t _ he => Quantization.Jets.checks F ho t u L he⟩

end ChartCollars
end BerryTabor.Canonical.Unity
