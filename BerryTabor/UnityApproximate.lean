module

public import BerryTabor.ScalarEuclidean
public import BerryTabor.DivisionCharacterSum

@[expose] public section


/-!
# Localized symbols allowing arbitrary bounded operator errors

The norm estimate suffices. No condition on the support of the operator
error is imposed.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}

attribute [local instance] Coordinate.instDivCircle Coordinate.instDivProb
variable {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {H : X → ℝ} {σ : Plane.Spatial d}


namespace ChartWindow

structure Localized (W : ChartWindow P)
    (Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (H : X → ℝ)
    (N : ℕ) (σ : Plane.Spatial d) (a : ℝ → PhasePoint d → ℂ) : Prop where
  growth : HasTemperateGrowth σ.val
  principal : ∀ w : PhasePoint d, w.1 ∈ tsupport W.ρ.val →
    σ.val (0,w) = (H (P.physical W.i w) : ℂ)
  equation : ∃ (K : Set (E d)) (k : ℕ) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m),
        Plane.Tail.Estimate (a h - Plane.Tail.slice σ h) K k (C*h^(N+d)) ∧
        ‖R‖ ≤ C*h^(N+d) ∧ Plane.LocalEquation (P.raw W.i) Q W.ρ h (a h) R

end ChartWindow

namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

def JointSymbol (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m)
    (W : ChartWindow P) (a : ℝ → PhasePoint d → ℂ) :=
  ∃ (K : Set (E d)) (j : ℕ) (B : ℝ), IsCompact K ∧ 0 ≤ B ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m,
        Plane.Tail.Estimate (a h - fun w => C.polynomial W f (h,w)) K j (B*h^accuracy d) ∧
        ‖R‖ ≤ B*h^accuracy d ∧ Plane.LocalEquation (P.raw W.i) q W.ρ h (a h) R

structure JointQuantization (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  chart : ∀ W : ChartWindow P, C.Growth W f ∧
    ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ), C.JointSymbol f q W a ∧ Bounds W a r ∧
      (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0)

theorem JointQuantization.equation (hq : C.JointQuantization f q) : C.Equation f q := by
  intro W
  obtain ⟨hg,a,r,⟨K,j,B,hK,hB,he⟩,_⟩ := hq.chart W
  exact ⟨hg,K,j,B,hK,hB,he.mono fun h hh => ⟨a h,hh⟩⟩

theorem JointQuantization.windows (hq : C.JointQuantization f q) :
    ∀ W : ChartWindow P, ∃ (σ : Plane.Spatial d) (a : ℝ → PhasePoint d → ℂ) (r : ℝ),
      W.Localized q f (Polar.forwardOrder d + Polar.loss d) σ a ∧ Bounds W a r ∧
        (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0) := by
  intro W
  obtain ⟨hg,a,r,hs,hb,hl⟩ := hq.chart W
  exact ⟨C.symbol W f hg,a,r,⟨C.growth W f hg,C.principal W f,hs⟩,hb,hl⟩

end Coefficients
end BerryTabor.Canonical.Unity

namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}

def CharactersApprox (A : Coordinate m π μ d) (I : Vec d →L[ℂ] Lp ℂ 2 m)
    (Q : Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (h : ℝ) (a : Point d → Angle d → ℂ)
    (R : Vec d →L[ℂ] Vec d) :=
  ∀ n : Label d, ∃ v : Q.domain, (v : Lp ℂ 2 m) = I (mFourierBasis n) ∧
    ∀ᵐ t ∂volume, t ∈ A.domain →
      A.pull (Q v) t = a (latticePoint h n) t * (mFourierBasis n : Vec d) t + R (mFourierBasis n) t

end BerryTabor.Toroidal.FourierLocal.Coordinate
