module

public import BerryTabor.ScalarMain
public import BerryTabor.DivisionWindowBound
public import BerryTabor.DivisionOffDiagonal

@[expose] public section


/-!
# Elliptic quantization in the original cotangent coordinates

The full local left symbol is a function of (h,q,p), smooth in (q,p).
Its difference from the prescribed Taylor sum is controlled by one
polynomial growth bound. The off-chart part vanishes over the input
support. Only the diagonal chart law and ordinary pseudolocality are
used in this definition.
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
open Function
variable {N : ℕ}


namespace Coefficients
variable (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
open Toroidal.FourierLocal

def LocalSymbol (W : ChartWindow P) (a : ℝ → PhasePoint d → ℂ) :=
  ∃ (K : Set (E d)) (r : ℕ) (B : ℝ), IsCompact K ∧ 0 ≤ B ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m,
        Plane.Tail.Estimate (a h - fun w => C.polynomial W f (h,w)) K r (B*h^accuracy d) ∧
        ‖R‖ ≤ B*h^accuracy d ∧ W.Away R ∧ Plane.LocalEquation (P.raw W.i) q W.ρ h (a h) R

structure Quantizes [CompactSpace M] [IsFiniteMeasure m] : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  off : Coordinate.OffDiagonal q
  chart : ∀ W : ChartWindow P, C.Growth W f ∧
    ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ), C.LocalSymbol f q W a ∧ Bounds W a r

variable {C f q}

theorem LocalSymbol.exact {W : ChartWindow P} {a : ℝ → PhasePoint d → ℂ}
    (hs : C.LocalSymbol f q W a) (hg : C.Growth W f) :
    W.Exact q f (forwardOrder d + Polar.loss d) (C.symbol W f hg) a :=
  ⟨C.growth W f hg,C.principal W f,hs⟩

namespace Quantizes
variable [CompactSpace M] [IsFiniteMeasure m] (hq : C.Quantizes f q)

include hq in
theorem equation : C.Equation f q := by
  intro W
  obtain ⟨hg,a,r,hs,_⟩ := hq.chart W
  exact ⟨hg,(hs.exact hg).classical.equation⟩

include hq in
theorem windows :
    ∀ W : ChartWindow P, ∃ (σ : Plane.Spatial d) (a : ℝ → PhasePoint d → ℂ) (r : ℝ),
      W.Exact q f (forwardOrder d + Polar.loss d) σ a ∧ Bounds W a r := by
  intro W
  obtain ⟨hg,a,r,hs,hb⟩ := hq.chart W
  exact ⟨_,a,r,hs.exact hg,hb⟩

end Quantizes
end Coefficients
end BerryTabor.Canonical.Unity
