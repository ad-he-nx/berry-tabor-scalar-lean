module

public import BerryTabor.DivisionWindowPeriodic

@[expose] public section


/-! # The angular extension depends only on the principal identity -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I}
    {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {a : ℝ → E d × E d → ℂ} {H : X → ℝ} {σ : Plane.Spatial d} {N : ℕ}
    {W : ChartWindow P}
open Division.Sample
namespace Tile
variable {T : Tile P} {r : ℝ}


theorem extended_initial {x : M} (hx : x ∈ T.image)
    (hi : ∀ x ∈ tsupport T.ρ.val, ∀ ξ, a 0 (x,ξ) = (H (P.physical T.i (x,ξ)) : ℂ))
    (hb : Bounds T.toChartWindow a r) :
    ∃ g f, BroadEstimates g f r ∧ Coordinate.PeriodicOn T.V (T.toChartWindow.convolved a) g ∧
      ∀ t ∈ T.domain, ∀ ξ, H (T.phase (t,ξ)) = f t ξ := by
  have he : EuclideanEstimates (T.toChartWindow.convolved a) T.region r := by
    refine ⟨convolved_bounds hb,hb.positive,?_,convolved_elliptic hb⟩
    intro x hx ξ
    rw [ChartWindow.convolved_zero,hi _ (T.region_supported hx),← Complex.ofReal_mul,
      Complex.ofReal_im]
  obtain ⟨g,f,hg,hp,hf⟩ := he.periodic T.compact_closure T.closure_region
    T.region_open T.region_cell ⟨_,T.closure_region (subset_closure hx.2)⟩
  refine ⟨g,f,hg,hp,?_⟩
  intro t ht ξ
  have hm := T.rep_mem_iff.mpr ht
  have hh := hf _ hm ((coord d).symm ξ)
  rw [torus_rep,ContinuousLinearEquiv.apply_symm_apply,ChartWindow.convolved_zero,
    hi _ (T.supported (subset_closure hm)),T.one _ hm,Complex.ofReal_one,mul_one,
    Complex.ofReal_re] at hh
  rw [T.phase_eq ht,hh]

end Tile
end BerryTabor.Canonical.Unity
