module

public import BerryTabor.DivisionWindowOuter
public import BerryTabor.DivisionWindowLocalized

@[expose] public section


/-! # A norm estimate with no support assumption on the error -/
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

variable [NeZero d]

theorem outside_localized (N : ℕ)
    (hw : ∀ W : ChartWindow P, ∃ (σ : Plane.Spatial d) (a : ℝ → E d × E d → ℂ),
      W.Localized Q H N σ a ∧ (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0))
    (hf : (T.coordinate h hv).LocalCut f)
    (hn : ∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∃ R : Vec d →L[ℂ] Lp ℂ 2 m, ‖R‖ ≤ t*E ∧ ∀ n : Label d,
      ∃ v : (Q t).domain,
        (v : Lp ℂ 2 m) = ((T.coordinate h hv).channelOp f).adjoint (mFourierBasis n) ∧
        T.defect h hv g (Q t v) = R (mFourierBasis n) := by

  obtain ⟨W,hi,hs,ho,hg⟩ := T.smaller hf.2 hn
  obtain ⟨σ,a,he,ha⟩ := hw W
  obtain ⟨K,k,C,hK,hC,hc⟩ := he.equation
  refine ⟨‖T.defect h hv g‖ * C * ‖T.native f‖,by positivity,?_⟩
  filter_upwards [hc,ha,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t hh ht (hp : 0 < t) (hl : t < 1)
  obtain ⟨R,-,hr,hf'⟩ := hh
  exact ⟨_,compose_bound hC hp.le hl.le hr (T.native f) (T.defect h hv g),
    T.off_chart h hv hf hi hs ho hg ht hf'⟩

end Tile
end BerryTabor.Canonical.Unity
