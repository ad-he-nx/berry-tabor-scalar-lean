module

public import BerryTabor.DivisionWindowApproxLeft
public import BerryTabor.DivisionWindowPrincipal

@[expose] public section


/-!
# Full elliptic configuration calculus from local Kohn–Nirenberg equations

Every localization is an ordinary Euclidean left quantization with a
spatially supported full symbol and an small arbitrary L² remainder. The Fourier configuration is obtained by wrapping
small cells of the given manifold atlas.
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
    [T2Space M]

variable [NeZero d]

include h hv in
theorem full_of_localized (N : ℕ) (hd : SmoothDomain m d Q)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q h))
    (hw : ∀ W : ChartWindow P, ∃ (σ : Plane.Spatial d) (a : ℝ → E d × E d → ℂ) (r : ℝ),
      W.Localized Q H N σ a ∧ Bounds W a r ∧ (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0)) :
    FullConfiguration m P.project μ H Q d := by
  refine ⟨h.continuous.measurable,fun x => ?_⟩
  obtain ⟨T,ht⟩ := Tile.cover P x
  obtain ⟨σ,a,r,e,hb,-⟩ := hw T.toChartWindow
  obtain ⟨g,f,hg,hp,hf⟩ := Tile.extended_initial ht (e.initial hb) hb
  obtain ⟨j,hj⟩ := hg.order
  have he := T.left_localized h hv e hp hg hd hs (fun W => by
    obtain ⟨σ',a',-,he,-,ha⟩ := hw W
    exact ⟨σ',a',he,ha⟩)
  refine ⟨T.coordinate h hv,ht,⟨⟨hg.classical.principal,hf,_,j,hj,
    he.right hg.angular ?_⟩⟩⟩

  filter_upwards [hs] with t ht
  have ha := LinearPMap.adjoint_isFormalAdjoint ht.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp ht] at ha

include h hv in
theorem Coefficients.JointQuantization.full [CompactSpace M] [IsManifold 𝓘(ℝ,E d) ∞ M]
    {k : ℕ} {C : Coefficients P k N} (hq : C.JointQuantization H Q) :
    FullConfiguration m P.project μ H Q d :=
  full_of_localized h hv (Polar.forwardOrder d + Polar.loss d)
    hq.equation.smooth hq.self hq.windows

end BerryTabor.Canonical.Unity
