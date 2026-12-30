module

public import BerryTabor.DivisionWindowReading

@[expose] public section


/-! # The loss outside the inner collar is small in L² operator norm -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a : ℝ → E d × E d → ℂ} {H : X → ℝ} {σ : Plane.Spatial d} {N : ℕ}
    {W : ChartWindow P}
variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

namespace Tile
variable (T : Tile P) {f g : SquareCut (Angle d)}
open Rare.Box (Label)

omit [TopologicalSpace M] [ChartedSpace (E d) M] [BorelSpace M] in
theorem compose_bound [NeZero d] {C t : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t) (hl : t ≤ 1)
    {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m} (hr : ‖R‖ ≤ C * t^(N+d))
    (F : Vec d →L[ℂ] PhysicalSpace d) (G : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) :
    ‖G.comp (R.comp F)‖ ≤ t * (‖G‖ * C * ‖F‖) := by
  have he : t^(N+d) ≤ t := by
    have hu := NeZero.pos d
    simpa only [pow_one] using
      pow_le_pow_of_le_one ht hl (show 1 ≤ N+d by omega)
  have hh := hr.trans (mul_le_mul_of_nonneg_left he hc)
  refine (G.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left
    ((R.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_)
  ring

end Tile
end BerryTabor.Canonical.Unity
