module

public import BerryTabor.DivisionWindowAbsorb
public import BerryTabor.DivisionWindowSmaller
public import BerryTabor.DivisionWindowNorm

@[expose] public section


/-!
# A bounded off-chart error obtained without a separate kernel law

Choose a physically smaller output collar where the second cutoff
is identically one. Its symbol is absorbed there by the cutoff. The
remaining contribution factors through the small L² remainder of the
classical equation.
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

theorem native_insert (hf : (T.coordinate h hv).LocalCut f)
    (n : Label d) :
    (P.raw T.i).insert (T.native f (mFourierBasis n)) =
      ((T.coordinate h hv).channelOp f).adjoint (mFourierBasis n) := by
  rw [← T.extends_op h hv f hf,insert,native,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

theorem packet_support (hf : (T.coordinate h hv).LocalCut f) (n : Label d) :
    tsupport (T.packet hf.1 hf.2 n : E d → ℂ) ⊆ T.central f := by
  have he : (T.packet hf.1 hf.2 n : E d → ℂ) = T.tested f n := rfl
  rw [he]
  exact T.tested_support hf.2 n

theorem native_action {t : ℝ} {a : E d × E d → ℂ}
    {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m}
    (ho : W.O ⊆ T.V) (hg : ∀ x ∈ W.O, g.val (torus x) = 1)
    (ha : ∀ x ∉ W.O, ∀ ξ, a (x,ξ) = 0)
    (he : Plane.LocalEquation (P.raw T.i) Q W.ρ t a R)
    {u : Amp d} (hu : tsupport (u : E d → ℂ) ⊆ tsupport W.ρ.val) :
    ∃ v : (Q t).domain,
      (v : Lp ℂ 2 m) = (P.raw T.i).insert (u.toLp 2) ∧
      T.defect h hv g (Q t v) = T.defect h hv g (R (u.toLp 2)) := by
  obtain ⟨hl,hh⟩ := he u hu
  obtain ⟨v,hv',hw⟩ := (Q t).mem_graph_iff.mp hh
  change Q t v = (P.raw T.i).insert (hl.toLp _) + R (u.toLp 2) at hw
  refine ⟨v,hv',?_⟩
  rw [hw,map_add,T.defect_zero h hv ho hg ha hl,zero_add]

theorem off_chart {t : ℝ} {a : E d × E d → ℂ}
    {R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m}
    (hf : (T.coordinate h hv).LocalCut f)
    (hi : W.i = T.i) (hs : T.central f ⊆ tsupport W.ρ.val)
    (ho : W.O ⊆ T.V) (hg : ∀ x ∈ W.O, g.val (torus x) = 1)
    (ha : ∀ x ∉ W.O, ∀ ξ, a (x,ξ) = 0)
    (he : Plane.LocalEquation (P.raw W.i) Q W.ρ t a R)
    (n : Label d) :
    ∃ v : (Q t).domain,
      (v : Lp ℂ 2 m) = ((T.coordinate h hv).channelOp f).adjoint (mFourierBasis n) ∧
      T.defect h hv g (Q t v) =
        (T.defect h hv g).comp (R.comp (T.native f)) (mFourierBasis n) := by
  rw [hi] at he
  obtain ⟨v,hv',hw⟩ := T.native_action h hv ho hg ha he ((T.packet_support h hv hf n).trans hs)
  rw [T.packet_eq hf.1 hf.2 n,T.native_insert h hv hf] at hv'
  rw [T.packet_eq hf.1 hf.2 n] at hw
  refine ⟨v,hv',?_⟩
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact hw

variable [NeZero d]

theorem outside (N : ℕ)
    (hw : ∀ W : ChartWindow P, ∃ (σ : Plane.Spatial d) (a : ℝ → E d × E d → ℂ),
      W.Exact Q H N σ a ∧ (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0))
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
  obtain ⟨R,-,hr,-,hf'⟩ := hh
  exact ⟨_,compose_bound hC hp.le hl.le hr (T.native f) (T.defect h hv g),
    T.off_chart h hv hf hi hs ho hg ht hf'⟩

end Tile
end BerryTabor.Canonical.Unity
