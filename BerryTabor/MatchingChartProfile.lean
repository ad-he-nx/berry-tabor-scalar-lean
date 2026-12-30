module

public import BerryTabor.MatchingChartVolume

@[expose] public section


/-!
# Canonical profile of a chart batch

The chart projection determines the profile on the physical band.
The normalized grid law determines the extension by zero off the band.
-/

noncomputable section

namespace BerryTabor.ChartModel.BoxCoordinates

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Rare.Box (Point core)
open Rare.Box.UnitGrid (profile)
open Batch (Frame)

variable {n m : ℕ} {V : PhaseBand} {r : Profile} {G : ChartModel (n+2) V r}
    {F : Fin m → Frame (n+2)} {L : ℝ} (X : BoxCoordinates G F L)

theorem density_local {A : Fin m → Point (n+2) → ℝ} (hL : 0 < L)
    (he : ∀ k, EqOn (A k) (X.normalized 0 k) (core 0 1))
    (hf : ∀ k, ContDiff ℝ ∞ (A k))
    (hi : ∀ k, Cube.Increasing (A k)) :
    ((Batch.density (fun k => profile (A k))).rescale (L^(n+2)) (pow_nonneg hL.le (n+2))).r =ᵐ[volume]
      (Icc V.a V.b).indicator r.r := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ h
    let : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Batch.density (fun k => profile (A k))).rescale (L^(n+2)) (pow_nonneg hL.le (n+2))).density_integrable _
  · intro s _ h
    let : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact (r.density_integrable _).indicator measurableSet_Icc
  intro s hs h
  let : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [setIntegral_indicator measurableSet_Icc, G.projection s hs]
  change (∫ x in s, L^(n+2) * ∑ k, (profile (A k)).r x) = _
  rw [integral_const_mul,integral_finsetSum _ (fun k _ =>
    (profile (A k)).density_integrable _),Finset.mul_sum]
  exact Fintype.sum_equiv X.j _ _ fun k => X.projection_local hL k
    (hf k).continuous.measurable (he k) (Cube.project (hf k) (hi k)) hs

theorem density_eq (hL : 0 < L)
    (hf : ∀ k, ContDiff ℝ ∞ (X.normalized 0 k))
    (hi : ∀ k, Cube.Increasing (X.normalized 0 k)) :
    (X.density hL).r =ᵐ[volume] (Icc V.a V.b).indicator r.r :=
  X.density_local hL (fun _ _ _ => rfl) hf hi

theorem automatic (hL : 0 < L) (hs : Batch.Moving.Simultaneous X.normalized)
    (hf : ∀ k, ContDiff ℝ ∞ (X.normalized 0 k))
    (hi : ∀ k, Cube.Increasing (X.normalized 0 k))
    (hr : ∀ᵐ x, x ∉ Icc V.a V.b → r.r x = 0) : RationalLaw (n+2) G.grid r := by
  apply X.rational hL hs hi
  refine (X.density_eq hL hf hi).trans ?_
  filter_upwards [hr] with x hx
  by_cases h : x ∈ Icc V.a V.b
  · exact indicator_of_mem h _
  · exact (indicator_of_notMem h _).trans (hx h).symm

end BerryTabor.ChartModel.BoxCoordinates
