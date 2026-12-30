module

public import BerryTabor.UnitySymbols

@[expose] public section


/-!
# Complete symbols supported in a spatial collar

Allow an extra spatial cutoff equal to one near the input. Its support
may extend outside the input support but stays inside a prescribed open
set on which the inverse half-density insertion is measured exactly.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

open Calibration Maslov Maslov.Geometry IntegralActions
open Rare.Box (Label)
open scoped RealInnerProductSpace
variable {P : CotangentAtlas m d X I} {D : Set (E d)}
open Polar (forwardOrder loss)
variable [BorelSpace M] {T : Type*}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}


structure ChartWindow (P : CotangentAtlas m d X I) where
  i : I
  ρ : Plane.Cut (E d)
  O : Set (E d)
  opened : IsOpen O
  inner : tsupport ρ.val ⊆ O
  outer : O ⊆ (P.chart i).e.target

structure ChartCollars (P : CotangentAtlas m d X I)
    (Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (H : T → X → ℝ) where
  self : ∀ t, ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q t h)
  dom : ∀ t, SmoothDomain m d (Q t)
  formula : ChartWindow P → T → Plane.Spatial d
  support : ∀ W, ∃ K : Set (E d), IsCompact K ∧ K ⊆ W.O ∧
    ∀ t h x ξ, (formula W t).val (h,x,ξ) ≠ 0 → x ∈ K
  realizes : ∀ W t, ∃ B : Plane.Complete (P.raw W.i) (Q t) (H t)
    W.ρ (forwardOrder d + loss d), B.B = formula W t

namespace Rack
variable [Fintype J] (R : Rack P J)

def window (i : J) (ρ : Plane.Cut (E d)) (hi : tsupport ρ.val ⊆ R.openUnit i) :
    ChartWindow P :=
  ⟨R.cover.label i,ρ,R.openUnit i,R.openUnit_open i,hi,fun _ h => h.1⟩

end Rack

namespace ChartCollars
variable (Z : ChartCollars P Q H) [Fintype J] (R : Rack P J)

theorem measured (i : J) (ρ : Plane.Cut (E d)) (hi : tsupport ρ.val ⊆ R.openUnit i) (t : T) :
    ∃ B : Plane.Complete (R.collar i).source (Q t) (H t) ρ (forwardOrder d + loss d),
      B.B = Z.formula (R.window i ρ hi) t := by
  obtain ⟨B,hB⟩ := Z.realizes (R.window i ρ hi) t
  obtain ⟨_,_,ho,hs⟩ := Z.support (R.window i ρ hi)
  have ha (h : ℝ) (x ξ : E d) (hn : (Plane.bump ρ).val (h,x,ξ) ≠ 0) : x ∈ R.openUnit i :=
    hi (subset_closure (show ρ.val x ≠ 0 by simpa [Plane.bump] using hn))
  have hb (h : ℝ) (x ξ : E d) (hn : B.B.val (h,x,ξ) ≠ 0) : x ∈ R.openUnit i := by
    rw [hB] at hn
    exact ho (hs t h x ξ hn)
  refine ⟨⟨B.B,B.leading,?_⟩,hB⟩
  intro K hk
  obtain ⟨L,hL,he⟩ := B.symbol K hk
  refine ⟨L,hL,?_⟩
  filter_upwards [he] with h hh
  obtain ⟨r,hr,hr',he'⟩ := hh
  refine ⟨r,hr,hr',fun s hs => ?_⟩
  rw [R.collar_packet _ ha,R.collar_packet _ hb]
  exact he' s hs

variable [CompactSpace M] [NeZero d] (A : ActionCoordinates P D)

def family : Quantization (A.sources R) Q H where
  self := Z.self
  dom t i := (R.collar i).domain (Z.dom t)
  O := R.openUnit
  opened := R.openUnit_open
  contains i x h := by
    change A.q (R.cover.label i) x.val ∈ R.openUnit i
    rw [A.position]
    exact R.openUnit_contains h
  formula i ρ hi := Z.formula (R.window i ρ hi)
  realizes := Z.measured R

end ChartCollars
end BerryTabor.Canonical.Unity
