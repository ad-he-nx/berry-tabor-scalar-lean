module

public import BerryTabor.DivisionDerivativeShift

@[expose] public section


/-! # Smoothness of the plane-wave symbol in both real coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Division.Sample
open Stationary MeasureTheory Set Topology Filter Function
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box renaming Point → VecP
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n k : ℕ} {r h : ℝ} {a : ℝ → E d × E d → ℂ}
open Transport.Plane
open Unity (Bounds ChartWindow CotangentAtlas coordinates)
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {W : ChartWindow P}

def joint (a : ℝ → E d × E d → ℂ) (h : ℝ) (z : (VecP d × VecP d) × E d) :=
  shifted a h z.1.1 (z.1.2,z.2)

theorem joint_growth (ha : HasTemperateGrowth (a h)) :
    HasTemperateGrowth (joint a h) := by
  have hi : HasTemperateGrowth
      (id : (VecP d × VecP d) × E d → (VecP d × VecP d) × E d) := .id
  have ht := (coord d).toContinuousLinearMap.hasTemperateGrowth.comp (Temp.snd hi)
  have he := (Temp.fst (Temp.fst hi)).add ((HasTemperateGrowth.const h).smul ht)
  exact coordinates_growth ha (Temp.snd (Temp.fst hi)) he

def carrier (z : (VecP d × VecP d) × E d) := phase z.2 z.1.2

theorem carrier_growth : HasTemperateGrowth (carrier (d := d)) := by
  have hi : HasTemperateGrowth
      (id : (VecP d × VecP d) × E d → (VecP d × VecP d) × E d) := .id
  exact Temp.osc ((coord d).symm.toContinuousLinearMap.hasTemperateGrowth.comp
    (Temp.snd (Temp.fst hi))) (Temp.snd hi)

theorem joint_identity (W : ChartWindow P) :
    (fun z : VecP d × VecP d => inCoordinates (W.convolved a) h z.1 z.2) =
      Temp.avg (𝓕 W.ρ.schwartz) (joint a h * carrier) := by
  ext1 z
  rw [convolved_coordinates]
  simp only [Temp.avg,convolution,Pi.mul_apply,joint,modulated,carrier]


theorem convolved_smooth (W : ChartWindow P) (ha : HasTemperateGrowth (a h)) :
    ContDiff ℝ ∞ (fun z : VecP d × VecP d => inCoordinates (W.convolved a) h z.1 z.2) := by
  rw [joint_identity]
  exact Temp.smooth _ ((joint_growth ha).mul carrier_growth)

end BerryTabor.Canonical.Division.Sample
