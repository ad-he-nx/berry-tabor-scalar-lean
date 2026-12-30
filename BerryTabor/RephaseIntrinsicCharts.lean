module

public import BerryTabor.RephaseIntrinsic

@[expose] public section


/-! # The intrinsic topology of the abstract cotangent bundle -/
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

variable (P : CotangentAtlas m d X I)

def localCoordinates (i : I) : PartialEquiv X (Space (d+d)) where
  toFun := (Bilinear.split d).symm ∘ P.read i
  invFun := P.physical i ∘ Bilinear.split d
  source := P.domain i
  target := Bilinear.split d ⁻¹' P.product i
  map_source' := by
    intro x hx
    rw [mem_preimage,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact P.read_maps i hx
  map_target' := fun _ h => P.physical_maps i h
  left_inv' := by
    intro x hx
    rw [Function.comp_apply,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,P.read_back i hx]
  right_inv' := by
    intro x hx
    have hh : Bilinear.split d x ∈ P.product i := hx
    rw [Function.comp_apply,Function.comp_apply,P.physical_back i hh,
      ContinuousLinearEquiv.symm_apply_apply]

theorem local_change (i j : I) :
    ((P.localCoordinates i).symm.trans (P.localCoordinates j)).source =
      Bilinear.split d ⁻¹' P.overlap i j := rfl

theorem local_smooth (i j : I) :
    ContDiffOn ℝ ∞ ((P.localCoordinates i).symm.trans (P.localCoordinates j))
      ((P.localCoordinates i).symm.trans (P.localCoordinates j)).source := by
  intro x hx
  have hh : Bilinear.split d x ∈ P.overlap i j := hx
  exact ((Bilinear.split d).symm.contDiff.contDiffAt.comp x
    ((transit_smooth hh).comp x (Bilinear.split d).contDiff.contDiffAt)).contDiffWithinAt

def chartCore : ChartedSpaceCore (Space (d+d)) X where
  atlas := range P.localCoordinates
  chartAt := fun x => P.localCoordinates (P.cover (P.project x)).choose
  mem_chart_source x := (P.cover (P.project x)).choose_spec
  chart_mem_atlas _ := mem_range_self _
  open_source := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [local_change]
    exact (P.overlap_open i j).preimage (Bilinear.split d).continuous
  continuousOn_toFun := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (P.local_smooth i j).continuousOn

end CotangentAtlas
end BerryTabor.Canonical.Unity
