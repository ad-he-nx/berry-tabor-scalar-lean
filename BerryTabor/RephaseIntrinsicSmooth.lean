module

public import BerryTabor.RephaseIntrinsicManifold

@[expose] public section


/-! # The intrinsic phase manifold carries the required smooth structure -/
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

open IsManifold
variable (P : CotangentAtlas m d X I)

theorem native_maximal (i : I) :
    P.nativeChart i ∈ maximalAtlas 𝓘(ℝ,Space (d+d)) ∞ P.Total :=
  subset_maximalAtlas (P.nativeChart_mem i)

theorem native_read (i : I) :
    ContMDiffOn 𝓘(ℝ,Space (d+d)) 𝓘(ℝ,E d × E d) ∞
      (P.bundle.read i) (P.bundle.domain i) := by
  have he : P.bundle.read i = Bilinear.split d ∘ P.nativeChart i := by
    funext x
    exact ((Bilinear.split d).apply_symm_apply _).symm
  rw [he]
  exact (Bilinear.split d).contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas (P.native_maximal i))

theorem native_physical (i : I) :
    ContMDiffOn 𝓘(ℝ,E d × E d) 𝓘(ℝ,Space (d+d)) ∞
      (P.bundle.physical i) (P.bundle.product i) := by
  have he : P.bundle.physical i = (P.nativeChart i).symm ∘ (Bilinear.split d).symm := by
    funext w
    change P.bundle.physical i w = P.bundle.physical i
      (Bilinear.split d ((Bilinear.split d).symm w))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [he]
  apply (contMDiffOn_symm_of_mem_maximalAtlas (P.native_maximal i)).comp
    (Bilinear.split d).symm.contDiff.contMDiff.contMDiffOn
  intro w hw
  change Bilinear.split d ((Bilinear.split d).symm w) ∈ P.bundle.product i
  rwa [ContinuousLinearEquiv.apply_symm_apply]

theorem nativeSmooth : P.bundle.Smooth (d+d) where
  forward := P.native_read
  back := P.native_physical
  continuous := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨i,hi⟩ := P.bundle.cover (P.bundle.project x)
    have ho : IsOpen (P.bundle.domain i) := (P.nativeChart i).open_source
    have hc := (P.native_read i).continuousOn.continuousAt (ho.mem_nhds hi)
    have he := (P.bundle.chart i).e.continuousAt_symm ((P.bundle.chart i).e.map_source hi)
    have he' : ContinuousAt (P.bundle.chart i).e.symm ((P.bundle.read i x).1) := he
    apply ((he'.comp continuousAt_fst).comp hc).congr_of_eventuallyEq
    filter_upwards [ho.eventually_mem hi] with y hy
    exact ((P.bundle.chart i).e.left_inv hy).symm

instance [T2Space M] : T2Space P.Total := P.nativeSmooth.hausdorff

instance [CompactSpace M] : SecondCountableTopology P.Total :=
  P.nativeSmooth.secondCountable

end CotangentAtlas
end BerryTabor.Canonical.Unity
