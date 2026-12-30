module

public import BerryTabor.DivisionWindowInitial
public import BerryTabor.DivisionReadbackWave
public import BerryTabor.RephaseTileClosure

@[expose] public section


/-! # An inner region of ellipticity for the full symbol -/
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

namespace Tile
variable (T : Tile P) {r : ℝ}


def region := {x | (1:ℝ)/2 < T.ρ.val x}

theorem region_open : IsOpen T.region :=
  isOpen_lt continuous_const T.ρ.smooth.continuous

theorem region_supported : T.region ⊆ tsupport T.ρ.val := by
  intro x hx
  refine subset_closure (show T.ρ.val x ≠ 0 from ?_)
  exact ((show (0:ℝ) < 1 / 2 by norm_num).trans hx).ne'

theorem region_cell : T.region ⊆ interior (cell T.o) :=
  T.region_supported.trans (T.inner.trans T.small)

theorem one_closure {x : E d} (hx : x ∈ closure T.V) : T.ρ.val x = 1 :=
  closure_minimal (s := T.V) (t := {x | T.ρ.val x = 1}) (fun y hy => T.one y hy)
    (isClosed_eq T.ρ.smooth.continuous continuous_const) hx

theorem closure_region : closure T.V ⊆ T.region := by
  intro x hx
  change _ < T.ρ.val x
  rw [T.one_closure hx]
  norm_num

variable [BorelSpace M] [NeZero d] {T}


theorem convolved_on (e : T.toChartWindow.Exact Q H N σ a)
    (hb : Bounds T.toChartWindow a r) (x : E d) (hx : x ∈ T.V) (ξ : E d) :
    T.toChartWindow.convolved a 0 ξ x = (H (P.physical T.i (x,ξ)) : ℂ) := by
  rw [ChartWindow.convolved_zero,e.initial hb _ (T.supported (subset_closure hx))]
  rw [T.one x hx,Complex.ofReal_one,mul_one]

theorem convolved_real (e : T.toChartWindow.Exact Q H N σ a)
    (hb : Bounds T.toChartWindow a r) (x : E d) (hx : x ∈ T.region) (ξ : E d) :
    (T.toChartWindow.convolved a 0 ξ x).im = 0 := by
  rw [ChartWindow.convolved_zero,e.initial hb _ (T.region_supported hx),← Complex.ofReal_mul,
    Complex.ofReal_im]

omit [BorelSpace M] [NeZero d] in
theorem convolved_elliptic (hb : Bounds T.toChartWindow a r) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ x ∈ T.region, ∀ ξ, symbolWeight r (coord d ξ) ≤
      C * ((T.toChartWindow.convolved a 0 ξ x).re + c) := by
  obtain ⟨C,c,hC,hc,he⟩ := hb.elliptic
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro x hx ξ
  have hh := he x (T.region_supported hx) ξ
  have hp := symbolWeight_pos r (coord d ξ)
  have ht : 0 ≤ (a 0 (x,ξ)).re + c := by
    exact nonneg_of_mul_nonneg_right (hp.le.trans hh) hC

  have hi : (1:ℝ)/2 ≤ T.ρ.val x := le_of_lt hx
  have hl := le_trans (le_abs_self _) (T.bound x)
  rw [ChartWindow.convolved_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,mul_assoc,mul_left_comm]
  change symbolWeight r (coord d ξ) ≤ C * (2 * ((a 0 (x,ξ)).re * T.ρ.val x + c))
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  nlinarith only [mul_le_mul_of_nonneg_right hi ht,mul_le_mul_of_nonneg_right hl hc]

end Tile
end BerryTabor.Canonical.Unity
