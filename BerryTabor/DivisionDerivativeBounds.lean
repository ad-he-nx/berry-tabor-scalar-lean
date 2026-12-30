module

public import BerryTabor.DivisionDerivativeRemainder
public import BerryTabor.DivisionDerivativeSmooth

@[expose] public section


/-! # A Euclidean left symbol supplies the estimates on a cut plane wave -/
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

theorem convolved_bounds (e : Bounds W a r) :
    EuclideanBounds (W.convolved a) r where
  smooth := by
    filter_upwards [e.smooth] with h hh
    exact convolved_smooth W hh
  derivative n := by
    obtain ⟨k,C,hC,hc⟩ := major_shifted e n
    obtain ⟨B,hB,hb⟩ := convolution_bound W.ρ n k
    refine ⟨B*C,mul_nonneg hB hC,?_⟩
    filter_upwards [hc,e.smooth] with h hh ha
    intro ξ y
    rw [convolved_coordinates,mul_assoc]
    exact hb _ (shifted_growth ha ξ) y _ (mul_nonneg hC (symbolWeight_pos _ _).le) (hh ξ y)
  variation n := by
    obtain ⟨k,C,hC,hc⟩ := major_variation e n
    obtain ⟨B,hB,hb⟩ := convolution_bound W.ρ n k
    refine ⟨B*C,mul_nonneg hB hC,?_⟩
    filter_upwards [hc,e.smooth] with h hh ha
    intro ξ η hη y
    have hu := shifted_growth ha ξ
    have hv := shifted_growth ha η
    have hw := (symbolWeight_pos (r-1) ξ).le
    rw [convolved_coordinates,convolved_coordinates,convolution_sub _ hv hu]
    exact (hb _ (hv.sub hu) y _ (by positivity) (hh ξ η hη y)).trans_eq (by ring)

  remainder n := by
    obtain ⟨k,C,hC,hc⟩ := major_remainder e n
    obtain ⟨B,hB,hb⟩ := convolution_bound W.ρ n k
    have hz := e.smooth.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
    refine ⟨B*C,mul_nonneg hB hC,?_⟩
    filter_upwards [hc,e.smooth.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
      self_mem_nhdsWithin] with h hh ha (hp : 0 < h)
    intro ξ y
    have hu := shifted_growth hz ξ
    have hv := shifted_growth ha ξ
    have hw := (symbolWeight_pos r ξ).le
    rw [convolved_coordinates,convolved_coordinates,convolution_sub _ hv hu]
    exact (hb _ (hv.sub hu) y _ (by positivity) (hh ξ y)).trans_eq (by ring)

end BerryTabor.Canonical.Division.Sample
