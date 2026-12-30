module

public import BerryTabor.RephaseTileInner

@[expose] public section


/-! # The angular extension agrees with the adjoint chart operator -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


variable [BorelSpace M]
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

theorem extends_op : (T.coordinate h hv).Extends (T.insert h hv) := by
  intro f hf u
  let z := f.raw u
  have hz : ∀ t ∉ T.domain, z t = 0 := by
    intro t ht
    have hh : f.val t = 0 := image_eq_zero_of_notMem_tsupport (fun hw => ht (hf.2 hw))
    simp [z,SquareCut.raw,hh]
  let w := T.insert h hv (f.op volume u)
  have he : f.op volume u =ᵐ[volume] z := f.op_apply u
  have hs : ∀ᵐ x ∂m, x ∉ T.image → w x = 0 := T.inserted_support h hv he hz
  have hi : (T.coordinate h hv).pull w = f.op volume u := by
    apply Lp.ext
    filter_upwards [T.pull_insert h hv (f.op volume u),he,(T.coordinate h hv).pull_apply w]
      with t ht hu hw
    by_cases h₁ : t ∈ T.domain
    · exact ht h₁
    rw [hw,(T.coordinate h hv).vanish _ h₁,hu,hz _ h₁,Complex.ofReal_zero,zero_mul]
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,T.local_inner h hv w v hs,hi,
    Coordinate.channelOp,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_right,
    f.selfAdjoint]


end Tile
end BerryTabor.Canonical.Unity

