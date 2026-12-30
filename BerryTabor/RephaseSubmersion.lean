module

public import BerryTabor.RephaseChartPoint

@[expose] public section


/-! # Submersion of the action projection in the original manifold structure -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [IsManifold 𝓘(ℝ,Space b) ∞ X]
    (A : ActionCoordinates P D)

theorem submersion (h : P.Smooth b) (T : Space b ≃L[ℝ] E d × E d)
    {p : X} (hp : p ∈ range A.phase) :
    IsSubmersionAt 𝓘(ℝ,Space b) 𝓘(ℝ,Rare.Box.Point d) ∞ A.action p := by
  obtain ⟨e,he,hf,hb,hm⟩ := A.action_chart h hp
  let c := e.symm.transHomeomorph T.symm.toHomeomorph
  let a := OpenPartialHomeomorph.refl (Rare.Box.Point d)
  let L := (T.trans (ContinuousLinearEquiv.prodComm ℝ (E d) (E d))).trans
    ((coord d).prodCongr (ContinuousLinearEquiv.refl ℝ (E d)))
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Space b) ∞ X := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact T.symm.contDiff.contMDiff.comp_contMDiffOn hb
    exact hf.comp T.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Rare.Box.Point d) ∞ (Rare.Box.Point d) := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact contMDiff_id.contMDiffOn
    exact contMDiff_id.contMDiffOn
  refine IsSubmersionAt.mk_of_charts L c a he (mem_univ _) hc ha (fun _ _ => mem_univ _) ?_
  intro z hz
  have ht : z ∈ c.target := by simpa using hz
  exact hm (T z) ht

end BerryTabor.Canonical.Unity.ActionCoordinates
