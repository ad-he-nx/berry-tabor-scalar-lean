module

public import BerryTabor.ScalarEuclidean

@[expose] public section


/-! # A single spatially localized symbol with arbitrary small off-chart operator -/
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

structure SupportedQuantization : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  chart : ∀ W : ChartWindow P, C.Growth W f ∧
    ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ), C.LocalSymbol f q W a ∧ Bounds W a r ∧
      (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0)

variable {C f q}

namespace SupportedQuantization
variable (hq : C.SupportedQuantization f q)

include hq in
theorem equation : C.Equation f q := by
  intro W
  obtain ⟨hg,a,r,hs,_⟩ := hq.chart W
  exact ⟨hg,(hs.exact hg).classical.equation⟩

include hq in
theorem windows :
    ∀ W : ChartWindow P, ∃ (σ : Plane.Spatial d) (a : ℝ → PhasePoint d → ℂ) (r : ℝ),
      W.Exact q f (forwardOrder d + Polar.loss d) σ a ∧ Bounds W a r ∧
        (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0) := by
  intro W
  obtain ⟨hg,a,r,hs,hb,hl⟩ := hq.chart W
  exact ⟨_,a,r,hs.exact hg,hb,hl⟩

end SupportedQuantization
end Coefficients
end BerryTabor.Canonical.Unity
