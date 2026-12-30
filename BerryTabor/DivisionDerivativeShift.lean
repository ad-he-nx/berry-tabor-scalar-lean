module

public import BerryTabor.DivisionDerivativeProduct
public import BerryTabor.DivisionWindowBound
public import BerryTabor.DivisionReadbackWave

@[expose] public section


/-! # The shifted symbol in real coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Division.Sample
open Stationary MeasureTheory Set Topology Filter Function
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box renaming Point → VecP
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n k : ℕ} {r h : ℝ} {a : ℝ → E d × E d → ℂ}

open Unity Transport.Plane
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {W : ChartWindow P}

def shifted (a : ℝ → E d × E d → ℂ) (h : ℝ) (ξ : VecP d) (z : VecP d × E d) :=
  coordinates a h (ξ + h • (coord d z.2)) z.1

theorem coordinates_growth (ha : HasTemperateGrowth (a h))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {y ξ : Z → VecP d} (hy : HasTemperateGrowth y) (hξ : HasTemperateGrowth ξ) :
    HasTemperateGrowth (fun z => coordinates a h (ξ z) (y z)) :=
  ha.comp (Temp.pair ((coord d).symm.toContinuousLinearMap.hasTemperateGrowth.comp hy)
    ((coord d).symm.toContinuousLinearMap.hasTemperateGrowth.comp hξ))

theorem shifted_growth (ha : HasTemperateGrowth (a h)) (ξ : VecP d) :
    HasTemperateGrowth (shifted a h ξ) := by
  have hi : HasTemperateGrowth (id : VecP d × E d → VecP d × E d) := .id
  exact coordinates_growth ha (Temp.fst hi) ((HasTemperateGrowth.const ξ).add
    ((HasTemperateGrowth.const h).smul
      ((coord d).toContinuousLinearMap.hasTemperateGrowth.comp (Temp.snd hi))))


theorem convolved_coordinates (W : ChartWindow P) (h : ℝ) (ξ : VecP d) :
    inCoordinates (W.convolved a) h ξ = convolution W.ρ (shifted a h ξ) := by
  ext1 y
  simp only [inCoordinates,ChartWindow.convolved,convolution,Temp.avg,modulated,phase,shifted,
    coordinates,map_add,map_smul,ContinuousLinearEquiv.symm_apply_apply,smul_eq_mul]

theorem convolution_sub (ρ : Cut (E d)) {u v : VecP d × E d → ℂ}
    (hu : HasTemperateGrowth u) (hv : HasTemperateGrowth v) :
    convolution ρ u - convolution ρ v = convolution ρ (u-v) := by
  ext1 y
  unfold convolution Temp.avg
  rw [Pi.sub_apply,← integral_sub (Temp.integrable _ (modulated_growth hu) y)
    (Temp.integrable _ (modulated_growth hv) y)]
  simp [modulated,sub_mul,mul_sub]

end BerryTabor.Canonical.Division.Sample
