module

public import BerryTabor.DivisionReadbackWave
public import BerryTabor.RephaseTileClosure

@[expose] public section


/-! # The complete symbol on a chart determined by one physical window -/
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
    [CompactSpace M] [T2Space M] [IsFiniteMeasure m]

namespace Tile
variable {T : Tile P} {g : ℝ → Rare.Box.Point d → Angle d → ℂ}

omit [CompactSpace M] [T2Space M] [IsFiniteMeasure m] in
theorem characters (e : T.toChartWindow.Exact Q H N σ a)
    (hp : Coordinate.PeriodicOn T.V (T.toChartWindow.convolved a) g) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, (T.coordinate h hv).Characters (T.insert h hv) (Q u) u (g u) := by
  refine (e.euclidean (subset_closure.trans T.supported)).characters hp
    (T.insert_basis h hv) (o := T.o) (fun _ ht => T.rep_mem_iff.mpr ht) ?_
  exact fun v _ => T.output h hv v

theorem ordinary (e : T.toChartWindow.Exact Q H N σ a)
    (hp : Coordinate.PeriodicOn T.V (T.toChartWindow.convolved a) g)
    (hd : SmoothDomain m d Q) (ho : Coordinate.OffDiagonal Q) :
    (T.coordinate h hv).Ordinary g Q where
  domain := T.inDomain h hv hd
  symbol := ⟨_,T.extends_op h hv,characters h hv e hp⟩
  separated := ho.separated.offChart (T.amplitude_continuous h hv)

end Tile
end BerryTabor.Canonical.Unity
