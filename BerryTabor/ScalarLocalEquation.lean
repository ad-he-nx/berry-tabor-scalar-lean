module

public import BerryTabor.ScalarTaylor

@[expose] public section


/-! # The finite classical expansion on compact coordinate tests -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)
open Function
variable {N : ℕ}


namespace Coefficients
variable (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)

abbrev accuracy (d : ℕ) := forwardOrder d + Polar.loss d + d

def Equation :=
  ∀ W : ChartWindow P, C.Growth W f ∧
    ∃ (K : Set (E d)) (r : ℕ) (B : ℝ), IsCompact K ∧ 0 ≤ B ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∃ (a : PhasePoint d → ℂ) (R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m),
          Plane.Tail.Estimate (a - fun w => C.polynomial W f (h,w)) K r (B*h^accuracy d) ∧
          ‖R‖ ≤ B*h^accuracy d ∧ Plane.LocalEquation (P.raw W.i) q W.ρ h a R

variable {C f q}

theorem Equation.expansion (he : C.Equation f q) : C.rule.Expansion f q := by
  intro W
  obtain ⟨hg,ha⟩ := he W
  refine ⟨C.symbol W f hg,C.support W f,⟨C.growth W f hg,C.principal W f,ha⟩,?_⟩
  intro w _
  exact EventuallyEq.of_eq (C.polynomial_eq W f)

theorem Equation.realizes (he : C.Equation f q) : C.rule.Realizes f q := he.expansion.realizes

theorem Equation.smooth [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E d) ∞ M]
    (he : C.Equation f q) : SmoothDomain m d q := he.realizes.smooth_domain

end Coefficients
end BerryTabor.Canonical.Unity
