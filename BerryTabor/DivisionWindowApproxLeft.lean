module

public import BerryTabor.DivisionWindowApproxOuter
public import BerryTabor.DivisionWindowCorrection
public import BerryTabor.UnityApproximateReading
public import BerryTabor.UnityApproximateSum
public import BerryTabor.DivisionWindowPeriodic

@[expose] public section


/-!
# The local operator equation from Euclidean full symbols alone

A larger window reads the symbol; a smaller one handles the norm of
the remaining operator. Neither an eigenbasis nor a kernel estimate
for the quantization is used.
-/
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

variable [NeZero d] [T2Space M]
    {p : ℝ → Rare.Box.Point d → Angle d → ℂ}
    {f₀ : Angle d → Rare.Box.Point d → ℝ} {r : ℝ}

theorem left_localized (e : T.toChartWindow.Localized Q H N σ a)
    (hp : Coordinate.PeriodicOn T.V (T.toChartWindow.convolved a) p)
    (he : BroadEstimates p f₀ r)
    (hd : SmoothDomain m d Q) (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q h))
    (hw : ∀ W : ChartWindow P, ∃ (σ : Plane.Spatial d) (a : ℝ → E d × E d → ℂ),
      W.Localized Q H N σ a ∧ (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0)) :
    (T.coordinate h hv).LeftFormula p Q := by
  intro f g hf hf' hg hg' hn
  obtain ⟨E,hE,hu⟩ := T.outside_localized h hv N hw ⟨hf,hf'⟩ hn
  obtain ⟨w,C,hw,hC,hc⟩ := he.angular
  obtain ⟨D,hD,hb⟩ := approximate h hv e hp
  refine ⟨E + ‖((T.coordinate h hv).channelOp g).adjoint‖ * D * ‖f.op volume‖,by positivity,?_⟩
  filter_upwards [hu,T.inDomain h hv hd,hs,hb,hc,
    self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t hh hdom hself hr hw' (ht : 0 < t) (hl : t < 1)

  obtain ⟨R,hR,hr'⟩ := hh
  obtain ⟨S,hS,hr⟩ := hr
  have ha := LinearPMap.adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hself] at ha
  refine ⟨_,Coordinate.restore_bound (A := T.coordinate h hv) (f := f) (g := g) hR hS,fun n => ?_⟩
  obtain ⟨v,hv',he⟩ := hr' n
  have hh := hr.inserted (T.extends_op h hv) hw hC hw' ht hl.le ⟨hf,hf'⟩ ⟨hg,hg'⟩ ha hdom n v hv'
  rw [T.defect_apply] at he
  exact ⟨v,hv',Coordinate.restore_apply n he hh⟩

end Tile
end BerryTabor.Canonical.Unity
