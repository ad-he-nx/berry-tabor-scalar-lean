module

public import BerryTabor.MatchingFrameCalc

@[expose] public section


/-!
# Projection profiles of a disjoint batch

A normalized cube contributes its profile times L^d to the physical
distribution. The finite sum is exactly the projection of volume on
the covered region.
-/
noncomputable section

namespace BerryTabor.Batch

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal
open Rare.Box (Point core partial₀)
open Rare.Box.UnitGrid (profile)

variable {m d n : ℕ} {L : ℝ} {H : Point d → ℝ} (F : Fin m → Frame d)

theorem projection (hL : 0 < L) (hm : Measurable H)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    {r : Fin m → Profile}
    (hp : ∀ i, (volume.restrict (core 0 1)).map (H ∘ (F i).chart L) =
      volume.withDensity fun x => ENNReal.ofReal ((r i).r x)) :
    (volume.restrict (⋃ i, core (F i).lo L)).map H =
      volume.withDensity fun x => ENNReal.ofReal
        (((density r).rescale (L^d) (pow_nonneg hL.le d)).r x) := by
  let f (i : Fin m) (x : ℝ) := ENNReal.ofReal ((r i).r x)
  have he (i) : (volume.restrict (core (F i).lo L)).map H =
      ENNReal.ofReal (L^d) • volume.withDensity (f i) := by
    rw [(F i).projection hL hm,hp]
  have hh : (fun x => ENNReal.ofReal (((density r).rescale (L^d) (pow_nonneg hL.le d)).r x))
      = ENNReal.ofReal (L^d) • ∑' i, f i := by
    funext x
    rw [tsum_fintype,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    exact (ENNReal.ofReal_mul (pow_nonneg hL.le d)).trans (congrArg _
      (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun i _ => (r i).nonneg x))
  rw [Measure.restrict_iUnion (s := fun i => core (F i).lo L) hd (fun _ => measurableSet_Icc),
    Measure.map_sum hm.aemeasurable,hh,withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    withDensity_tsum (f := f) (fun i => (r i).measurable.ennreal_ofReal)]
  simp_rw [he,Measure.sum_fintype,Finset.smul_sum]

theorem projection_regular {H : Point (n+2) → ℝ} (F : Fin m → Frame (n+2))
    (hL : 0 < L) (hf : ContDiff ℝ ∞ H)
    (hd : Pairwise fun i j => Disjoint (core (F i).lo L) (core (F j).lo L))
    (hp : ∀ i, ∀ x ∈ core (F i).lo L,
      if (F i).rev then partial₀ H x < 0 else 0 < partial₀ H x) :
    (volume.restrict (⋃ i, core (F i).lo L)).map H =
      volume.withDensity fun x => ENNReal.ofReal
        (((density (fun i => profile (H ∘ (F i).chart L))).rescale (L^(n+2))
          (pow_nonneg hL.le (n+2))).r x) := by
  apply projection F hL hf.continuous.measurable hd
  intro i
  exact Cube.project (hf.comp ((F i).chart_smooth L)) ((F i).increasing hL hf (hp i))

end BerryTabor.Batch
