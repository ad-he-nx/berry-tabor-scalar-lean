module

public import BerryTabor.DivisionReadbackLaw
public import BerryTabor.UnityEuclidean

@[expose] public section


/-!
# Symbol estimates for an ordinary left quantization

The symbol is measured in the linear coordinates of the chart. The
first momentum derivative gains one order. No gain in the order is
needed for the difference between the full and principal symbols.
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

open Function
open Rare.Box (Point)

def coordinates (a : ℝ → E d × E d → ℂ) (h : ℝ) (ξ y : Rare.Box.Point d) :=
  a h ((coord d).symm y,(coord d).symm ξ)

structure Bounds (W : ChartWindow P) (a : ℝ → E d × E d → ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  elliptic : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ x ∈ tsupport W.ρ.val, ∀ ξ,
      symbolWeight r (coord d ξ) ≤ C * ((a 0 (x,ξ)).re + c)
  smooth : ∀ᶠ h : ℝ in 𝓝[≥] 0, HasTemperateGrowth (a h)
  derivative : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ i ≤ n, ∀ ξ y, ‖iteratedFDeriv ℝ i (coordinates a h ξ) y‖ ≤ C * symbolWeight r ξ

  mixed : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ i ≤ n, ∀ y, Differentiable ℝ (fun ξ => iteratedFDeriv ℝ i (coordinates a h ξ) y) ∧
      ∀ ξ, ‖fderiv ℝ (fun η => iteratedFDeriv ℝ i (coordinates a h η) y) ξ‖ ≤
        C * symbolWeight (r-1) ξ
  remainder : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ i ≤ n, ∀ ξ y, ‖iteratedFDeriv ℝ i (coordinates a h ξ - coordinates a 0 ξ) y‖ ≤
      h * (C * symbolWeight r ξ)

end BerryTabor.Canonical.Unity
