module

public import BerryTabor.DivisionWindowRegion
public import BerryTabor.DivisionDerivativeBounds
public import BerryTabor.UnityPeriodic

@[expose] public section


/-! # Extension of a physical chart symbol to a periodic symbol -/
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
open Division.Sample
namespace Tile
variable {T : Tile P} {r : ℝ} [NeZero d]


theorem estimates (e : T.toChartWindow.Exact Q H N σ a)
    (hb : Bounds T.toChartWindow a r) :
    EuclideanEstimates (T.toChartWindow.convolved a) T.region r where
  toEuclideanBounds := convolved_bounds hb
  positive := hb.positive
  real := convolved_real e hb
  elliptic := convolved_elliptic hb

theorem extended {x : M} (hx : x ∈ T.image) (e : T.toChartWindow.Exact Q H N σ a)
    (hb : Bounds T.toChartWindow a r) :
    ∃ g f, BroadEstimates g f r ∧ Coordinate.PeriodicOn T.V (T.toChartWindow.convolved a) g ∧
      ∀ t ∈ T.domain, ∀ ξ, H (T.phase (t,ξ)) = f t ξ := by
  obtain ⟨g,f,hg,hp,hf⟩ := (estimates e hb).periodic T.compact_closure T.closure_region
    T.region_open T.region_cell ⟨_,T.closure_region (subset_closure hx.2)⟩
  refine ⟨g,f,hg,hp,?_⟩
  intro t ht ξ
  have hh := hf _ (T.rep_mem_iff.mpr ht) ((coord d).symm ξ)
  rw [torus_rep,ContinuousLinearEquiv.apply_symm_apply,
    convolved_on e hb _ (T.rep_mem_iff.mpr ht),Complex.ofReal_re] at hh
  rw [T.phase_eq ht,hh]

end Tile
end BerryTabor.Canonical.Unity
