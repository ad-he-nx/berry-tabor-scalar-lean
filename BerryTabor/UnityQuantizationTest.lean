module

public import BerryTabor.UnityUncut
public import BerryTabor.UnityTestError

@[expose] public section


/-!
# The scalar quantization criterion as a norm estimate on smooth tests

One symbol per chart suffices. For each nested pair of spatial cutoffs the
operator applied to a test is compared in the physical norm with an ordinary
left Fourier integral. No remainder operator is part of the assumptions.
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


variable {i : I}

def ChartTest (P : CotangentAtlas m d X I) (i : I)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (a : ℝ → PhasePoint d → ℂ) :=
  ∀ ρ χ : Plane.Cut (E d), tsupport χ.val ⊆ (P.chart i).e.target →
    (∀ x ∈ tsupport ρ.val, χ.val =ᶠ[𝓝 x] 1) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Plane.TestError (P.raw i) q ρ h (outputSymbol χ a h) (B*h^accuracy d)

theorem ChartTest.acts (ht : ChartTest P i q a)
    (ha : PhysicalClass (P.chart i).e.target a r) : ChartAction P i q a := by
  intro ρ χ hc hρ
  obtain ⟨B,hB,hb⟩ := ht ρ χ hc hρ
  obtain ⟨δ,hd,hδ,-⟩ := ha.global (P.chart i).e.open_target hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd)]
    with h he (hp : 0 < h) (hl : h < δ)
  exact he.localEquation (by positivity) (hδ.growth ha.positive ⟨hp.le,hl.le⟩)

theorem ChartAction.test (ht : ChartAction P i q a) : ChartTest P i q a := by
  intro ρ χ hc hρ
  obtain ⟨B,hB,hb⟩ := ht ρ χ hc hρ
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh
  obtain ⟨R,hR,he⟩ := hh
  exact he.testError hR

structure TestedQuantization (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  order : accuracy d ≤ N+1
  chart : ∀ i : I, ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ),
    PhysicalClass (P.chart i).e.target a r ∧ C.ChartTaylor f i a ∧ ChartTest P i q a

theorem TestedQuantization.toChart (hq : C.TestedQuantization f q) :
    C.ChartQuantization f q := by
  refine ⟨hq.self,hq.order,fun i => ?_⟩
  obtain ⟨a,r,ha,he,ht⟩ := hq.chart i
  exact ⟨a,r,ha,he,ht.acts ha⟩

theorem TestedQuantization.joint (hq : C.TestedQuantization f q) :
    C.JointQuantization f q := hq.toChart.joint

theorem ChartQuantization.toTests (hq : C.ChartQuantization f q) :
    C.TestedQuantization f q := by
  refine ⟨hq.self,hq.order,fun i => ?_⟩
  obtain ⟨a,r,ha,he,ht⟩ := hq.chart i
  exact ⟨a,r,ha,he,ht.test⟩

end Coefficients
end BerryTabor.Canonical.Unity
