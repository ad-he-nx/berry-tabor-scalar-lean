module

public import BerryTabor.DivisionEuclidean
public import BerryTabor.UnityCollars

@[expose] public section


/-! # On the inner patch the inverse density factors cancel -/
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

theorem CotangentAtlas.read_raw (P : CotangentAtlas m d X I) (i : I) (u : PhysicalSpace d) :
    ∀ᵐ x ∂volume, x ∈ (P.chart i).e.target →
      (P.chart i).forward.pull ((P.raw i).insert u) x = u x := by
  let A := P.chart i
  filter_upwards [A.forward.pull_apply ((P.raw i).insert u),
    A.forward.ae_local ((P.raw i).insert_apply u)] with x hw hr
  intro hx
  have hn := (A.positive x hx).ne'
  rw [hw,hr hn]
  change ((A.w x) : ℂ) * (((1 : ℝ) : ℂ) * ((A.wInv (A.e.symm x) : ℂ) * u (A.e (A.e.symm x)))) = _
  rw [A.inv_mem (A.e.map_target hx),A.e.right_inv hx,Complex.ofReal_one,one_mul,
    Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn),one_mul]

end BerryTabor.Canonical.Unity
