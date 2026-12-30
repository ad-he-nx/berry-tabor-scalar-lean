module

public import BerryTabor.ScalarFixedRule
public import BerryTabor.DivisionClassicalFormula

@[expose] public section


/-!
# Scalar classical expansion in position coordinates

A fixed smooth position cutoff surrounds the support of the input.
Beyond the finite expansion one only needs polynomial growth of the
remainder and a small bounded off-chart operator.
-/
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

open Polar (loss)

namespace FixedRule
variable (R : FixedRule P k)

def Expansion (h : X → ℝ) (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ W : ChartWindow P, ∃ σ : Plane.Spatial d,
    (∀ a x ξ, σ.val (a,x,ξ) ≠ 0 → x ∈ R.region W) ∧
    Plane.ClassicalFormula (P.raw W.i) q h W.ρ (forwardOrder d + loss d) σ ∧
    ∀ w : PhasePoint d, w.1 ∈ W.O →
      σ.val =ᶠ[𝓝 ((0:ℝ),w)] (R.formula W).read (h ∘ P.physical W.i)

theorem Expansion.realizes {R : FixedRule P k}
    {h : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} (he : R.Expansion h q) :
    R.Realizes h q := by
  intro W
  obtain ⟨σ,hs,hh,hg⟩ := he W
  exact ⟨σ,hs,hh.leftFormula,hg⟩

end FixedRule
end BerryTabor.Canonical.Unity
