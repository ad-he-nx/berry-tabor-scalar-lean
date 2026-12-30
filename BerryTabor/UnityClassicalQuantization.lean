module

public import BerryTabor.UnityMatchingTail
public import BerryTabor.UnityClassicalEstimates
public import BerryTabor.ScalarMomentum
public import BerryTabor.UnityApproximate
public import BerryTabor.UnityClassicallyQuantizes

@[expose] public section


/-!
# Smooth classical left symbols with arbitrary bounded errors

A local symbol is spatially compact. Its Taylor coefficients are prescribed
by the scalar rule. Polynomial growth of the Taylor coefficients and the
uniform error in the truncated expansion are conclusions.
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

namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}


structure LocalAction (W : ChartWindow P)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (a : ℝ → PhasePoint d → ℂ) : Prop where
  spatial : ∃ K : Set (E d), IsCompact K ∧ K ⊆ W.O ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ K, ∀ ξ, a h (x,ξ) = 0
  localAction : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m,
      ‖R‖ ≤ D*h^accuracy d ∧ Plane.LocalEquation (P.raw W.i) q W.ρ h (a h) R

structure ClassicalQuantization (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  order : accuracy d ≤ N+1
  chart : ∀ W : ChartWindow P, ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ),
    ClassicalEstimates W a r ∧ C.Taylor W f a ∧ LocalAction W q a

theorem LocalAction.localized (he : LocalAction W q a)
    (hn : accuracy d ≤ N+1) (ht : C.Taylor W f a) (hs : ClassicalEstimates W a r) :
    C.Growth W f ∧ C.JointSymbol f q W a ∧ Bounds W a r ∧
      (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ W.O, ∀ ξ, a h (x,ξ)=0) := by
  obtain ⟨δ,hd,ha,_⟩ := hs.uniform
  obtain ⟨K,hk,hK,hu⟩ := he.spatial
  refine ⟨ht.growth hs.positive hd ha,?_,hs.bounds,hu.mono fun _ hh _ hx =>
    hh _ (fun h => hx (hK h))⟩
  obtain ⟨L,j,B,hL,hB,hb⟩ := ht.estimate hn hs.positive hd ha hk hu
  obtain ⟨D,hD,he'⟩ := he.localAction
  refine ⟨L,j,B+D,hL,add_nonneg hB hD,?_⟩
  filter_upwards [hb,he',self_mem_nhdsWithin] with h hh hu' (hp : 0 < h)
  obtain ⟨R,hR,hl⟩ := hu'
  exact ⟨R,hh _ (le_add_of_nonneg_right hD),hR.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (by positivity)),hl⟩

theorem ClassicalQuantization.joint (hq : C.ClassicalQuantization f q) :
    C.JointQuantization f q := by
  refine ⟨hq.self,fun W => ?_⟩
  obtain ⟨a,r,hs,ht,he⟩ := hq.chart W
  exact ⟨(he.localized hq.order ht hs).1,a,r,(he.localized hq.order ht hs).2⟩

theorem JointSymbol.approx (ha : C.JointSymbol f q W a) : C.Approximates f W a := by
  obtain ⟨K,j,B,-,-,he⟩ := ha
  exact ⟨K,j,B,he.mono fun _ hr => hr.choose_spec.1⟩

theorem JointQuantization.elliptic (hq : C.JointQuantization f q) : C.Elliptic f := by
  intro W
  obtain ⟨hg,a,r,hs,hb,-⟩ := hq.chart W
  exact ⟨hg,a,r,hs.approx,hb⟩

theorem ClassicallyQuantizes.classical (hq : C.ClassicallyQuantizes f q) :
    C.ClassicalQuantization f q := by
  refine ⟨hq.self,hq.order,fun W => ?_⟩
  obtain ⟨a,r,hs,ht,he⟩ := hq.chart W
  refine ⟨a,r,hs,ht,he.spatial,?_⟩
  obtain ⟨D,hD,hd⟩ := he.localAction
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with h hh
  obtain ⟨R,hR,_,hr⟩ := hh
  exact ⟨R,hR,hr⟩

end Coefficients
end BerryTabor.Canonical.Unity
