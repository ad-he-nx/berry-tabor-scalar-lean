module

public import BerryTabor.DivisionWindowInitial
public import BerryTabor.UnityApproximate

@[expose] public section


/-!
# Principal identity with an arbitrary bounded operator remainder

The order-h bound on the difference and the positive-order classical
expansion identify the same principal symbol on the input support.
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

variable {r : ℝ}

theorem ChartWindow.Localized.limit [NeZero d] (e : W.Localized Q H N σ a) (w : E d × E d) :
    Tendsto (fun h => a h w) (𝓝[>] 0) (𝓝 (σ.val (0,w))) := by
  obtain ⟨K,k,C,_,_,hc⟩ := e.equation
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

  have hs : Tendsto (fun h => σ.val (h,w)) (𝓝[>] 0) (𝓝 (σ.val (0,w))) :=
    (σ.smooth.continuous.tendsto _).comp (hi.prodMk_nhds tendsto_const_nhds)
  have ht := ((hi.pow (N+d)).const_mul C).mul_const ((1 + ‖w.2‖)^k)
  rw [zero_pow (show N+d ≠ 0 by have := NeZero.ne d; omega),mul_zero,zero_mul] at ht
  have ha : Tendsto (fun h => a h w - σ.val (h,w)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hc] with h hh
    obtain ⟨_,he,_⟩ := hh
    exact he.major w.1 w.2
  simpa only [zero_add,sub_add_cancel] using ha.add hs

theorem ChartWindow.Localized.initial [NeZero d] (e : W.Localized Q H N σ a)
    (hb : Bounds W a r) (x : E d) (hx : x ∈ tsupport W.ρ.val) (ξ : E d) :
    a 0 (x,ξ) = (H (P.physical W.i (x,ξ)) : ℂ) :=
  (tendsto_nhds_unique (hb.tendsto _) (e.limit _)).trans (e.principal _ hx)

end BerryTabor.Canonical.Unity
