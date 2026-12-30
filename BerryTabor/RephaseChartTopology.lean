module

public import BerryTabor.RephaseChartUnique

@[expose] public section


/-! # Topology of cotangent phase space from the configuration atlas -/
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

open TopologicalSpace
variable [TopologicalSpace X] [ChartedSpace (Space b) X] (h : P.Smooth b)

include h in
theorem Smooth.hausdorff [T2Space M] : T2Space X := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y he
  by_cases hm : P.project x = P.project y
  · obtain ⟨i,hi⟩ := P.cover (P.project x)
    have hj : P.project y ∈ (P.chart i).e.source := hm ▸ hi
    have hn : (h.chart i) x ≠ (h.chart i) y := fun hc => he (P.read_injOn i hi hj hc)
    exact ((h.chart i).continuousAt hi).tendsto.disjoint
      (disjoint_nhds_nhds.mpr hn) ((h.chart i).continuousAt hj).tendsto
  exact h.continuous.continuousAt.tendsto.disjoint
    (disjoint_nhds_nhds.mpr hm) h.continuous.continuousAt.tendsto

include h in
theorem Smooth.secondCountable [CompactSpace M] [MeasurableSpace X] [BorelSpace X] :
    SecondCountableTopology X := by
  obtain ⟨s,hs⟩ := P.finite_cover
  let U (i : s) := P.domain i.val
  have : ∀ i, SecondCountableTopology (U i) :=
    fun i => (h.chart i.val).secondCountableTopology_source
  apply secondCountableTopology_of_countable_cover (U := U) (fun _ => h.domain_open _)
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,hx⟩ := hs x
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

include h in
theorem Smooth.projection : ContMDiff 𝓘(ℝ,Space b) 𝓘(ℝ,E d) ∞ P.project := by
  intro x
  obtain ⟨i,hi⟩ := P.cover (P.project x)
  have hc := (h.forward i).contMDiffAt ((h.domain_open i).mem_nhds hi)
  have he := (P.chart i).back _ ((P.chart i).e.map_source hi)
  apply (he.comp x (contDiff_fst.contMDiff.contMDiffAt.comp x hc)).congr_of_eventuallyEq
  filter_upwards [(h.domain_open i).eventually_mem hi] with y hy
  exact ((P.chart i).e.left_inv hy).symm

end CotangentAtlas
end BerryTabor.Canonical.Unity
