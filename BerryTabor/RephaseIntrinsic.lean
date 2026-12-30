module

public import BerryTabor.RephaseChartTopology

@[expose] public section


/-! # Smoothness of all physical coordinate changes from cotangent covariance alone -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff ENNReal NNReal
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace CotangentAtlas
open scoped RealInnerProductSpace
variable {i j : I} {w : E d × E d}

theorem overlap_eq (P : CotangentAtlas m d X I) (i j : I) :
    P.overlap i j = ((P.chart i).into (P.chart j)).source ×ˢ (univ : Set (E d)) := by
  ext ⟨x,ξ⟩
  refine ⟨fun h => ⟨overlap_base h,mem_univ _⟩,fun h => ⟨⟨h.1.1,mem_univ _⟩,?_⟩⟩
  change P.project (P.physical i (x,ξ)) ∈ (P.chart j).e.source
  rw [P.base _ _ h.1.1]
  exact h.1.2

theorem overlap_open (P : CotangentAtlas m d X I) (i j : I) : IsOpen (P.overlap i j) := by
  rw [overlap_eq]
  exact ((P.chart i).into (P.chart j)).open_source.prod isOpen_univ

theorem second_explicit (hw : w ∈ P.overlap i j) :
    P.second i j w = covector ((P.chart j).into (P.chart i)) (P.first i j w) w.2 := by
  rcases w with ⟨x,ξ⟩
  let f := (P.chart i).into (P.chart j)
  let g := (P.chart j).into (P.chart i)
  have he : x ∈ f.source := overlap_base hw
  have hh : f x ∈ g.source := f.map_source he
  have hc : P.physical j (f x,covector g (f x) ξ) = P.physical i (x,ξ) :=
    (P.covariant j i _ hh _).trans (congrArg (fun y => P.physical i (y,ξ)) (f.left_inv he))
  rw [first_eq hw]
  exact (congrArg (P.momentum j) hc.symm).trans (P.mom _ _ hh.1 _)

theorem first_smooth (hw : w ∈ P.overlap i j) : ContDiffAt ℝ ∞ (P.first i j) w := by
  apply (((P.chart i).into_smooth (P.chart j) (overlap_base hw)).comp w
    contDiffAt_fst).congr_of_eventuallyEq
  exact ((P.overlap_open i j).eventually_mem hw).mono fun _ hz => first_eq hz

theorem second_smooth (hw : w ∈ P.overlap i j) : ContDiffAt ℝ ∞ (P.second i j) w := by
  have hs : P.first i j w ∈ ((P.chart j).into (P.chart i)).source := by
    rw [first_eq hw]
    exact ((P.chart i).into (P.chart j)).map_source (overlap_base hw)
  have hf := ((P.chart j).into_smooth (P.chart i) hs).fderiv_right (m := ∞) (by simp)
  let L := InnerProductSpace.toDual ℝ (E d)
  have hg := (L.contDiff.contDiffAt.comp w contDiffAt_snd).clm_comp
    (hf.comp w (first_smooth hw))
  apply (L.symm.contDiff.contDiffAt.comp w hg).congr_of_eventuallyEq
  exact ((P.overlap_open i j).eventually_mem hw).mono fun _ hz => second_explicit hz

theorem transit_smooth (hw : w ∈ P.overlap i j) :
    ContDiffAt ℝ ∞ (P.transit i j) w :=
  (first_smooth hw).prodMk (second_smooth hw)

end CotangentAtlas
end BerryTabor.Canonical.Unity
