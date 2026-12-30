module

public import BerryTabor.ClassicalSeriesJets

@[expose] public section


/-!
# Asymptotic expansions with arbitrary finite-order coefficient rules
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
    {f : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

namespace ClassicalRule

/-- Fill the unused nonpositive parameter values of a local symbol.
All operator tests use only positive parameters. -/
def complete (P : CotangentAtlas m d X I) (i : I) (f : X → ℝ)
    (a : ℝ → PhasePoint d → ℂ) (h : ℝ) :=
  if 0 < h then a h else Coefficients.chartTop P i f

theorem complete_pos (P : CotangentAtlas m d X I) (i : I) (f : X → ℝ)
    (a : ℝ → PhasePoint d → ℂ) {h : ℝ} (hh : 0 < h) :
    complete P i f a h = a h := ite_eq_left hh

def residual (b : ℝ → PhasePoint d → ℂ) (h : ℝ) :=
  if 0 < h then b h else 0

/-- An asymptotic expansion at all orders in the positive semiclassical
parameter. Each order has its own uniform remainder, with no differentiability
in the parameter assumed. The order here is the common upper momentum order. -/
structure ClassicalExpansion (C : ClassicalRule P) (i : I) (f : X → ℝ)
    (a : ℝ → PhasePoint d → ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  elliptic : ∀ K : Set (E d), IsCompact K → K ⊆ (P.chart i).e.target →
    ∃ A c : ℝ, 0 < A ∧ 0 ≤ c ∧
      ∀ x ∈ K, ∀ ξ, symbolWeight r (coord d ξ) ≤ A * (f (P.physical i (x,ξ)) + c)
  principal : LocalOrder (P.chart i).e.target r (fun _ => Coefficients.chartTop P i f)
  rest : ∀ j, LocalOrder (P.chart i).e.target r (fun _ => C.raw i f j)
  expansion : ∀ N : ℕ, ∃ b : ℝ → PhasePoint d → ℂ,
    LocalOrder (P.chart i).e.target r (residual b) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ w : PhasePoint d, w.1 ∈ (P.chart i).e.target →
      a h w = Coefficients.chartTop P i f w +
        (∑ j : Fin N, (h:ℂ)^(j.val+1) * C.raw i f j.val w) + (h:ℂ)^(N+1)*b h w

variable {C : ClassicalRule P} {i : I}

/-- Project the coefficient jets through an arbitrary finite order. -/
theorem ClassicalExpansion.finite (ha : C.ClassicalExpansion i f a r) (N : ℕ)
    {a' : ℝ → PhasePoint d → ℂ}
    (h₀ : ∀ w : PhasePoint d, w.1 ∈ (P.chart i).e.target →
      a' 0 w = Coefficients.chartTop P i f w)
    (he : a' =ᶠ[𝓝[>] 0] a) :
    ∃ b, (C.finiteRule N).ExpansionAt i f a' b r := by
  obtain ⟨b,hb,hb'⟩ := ha.expansion N
  refine ⟨residual b,ha.positive,ha.elliptic,ha.principal,fun j => ha.rest j.val,hb,?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [eventually_nhdsWithin_iff.mp hb',eventually_nhdsWithin_iff.mp he]
    with h hh he' (hp : 0 ≤ h) w hw
  rcases hp.eq_or_lt with rfl | hpos
  · simp [h₀ w hw]
  rw [he' hpos,residual,ite_eq_left hpos]
  exact hh hpos w hw

theorem ClassicalExpansion.truncate (ha : C.ClassicalExpansion i f a r) :
    ∃ b, C.truncate.ExpansionAt i f (complete P i f a) b r := by
  refine ha.finite (9*d+8) (fun _ _ => ?_) ?_
  · rw [complete,ite_eq_right (lt_irrefl _)]
  filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
  exact complete_pos P i f a hp

theorem ClassicalExpansion.truncate_of_zero (ha : C.ClassicalExpansion i f a r)
    (h₀ : ∀ w : PhasePoint d, w.1 ∈ (P.chart i).e.target →
      a 0 w = Coefficients.chartTop P i f w) :
    ∃ b, C.truncate.ExpansionAt i f a b r :=
  ha.finite (9*d+8) h₀ EventuallyEq.rfl

variable [BorelSpace M]

theorem ClassicalExpansion.truncate_test (ha : C.ClassicalExpansion i f a r)
    (ht : Coefficients.ChartTest P i q a) :
    ∃ b, C.truncate.ExpansionAt i f (complete P i f a) b r ∧
      Coefficients.ChartTest P i q (complete P i f a) := by
  obtain ⟨b,hb⟩ := ha.truncate
  refine ⟨b,hb,?_⟩
  intro ρ χ hc hρ
  obtain ⟨B,hB,hb'⟩ := ht ρ χ hc hρ
  refine ⟨B,hB,?_⟩
  filter_upwards [hb',self_mem_nhdsWithin] with h hh (hp : 0 < h)
  have he : outputSymbol χ (complete P i f a) h = outputSymbol χ a h := by
    funext w
    simp only [outputSymbol,complete_pos P i f a hp]
  rwa [he]

/-- Passing to the finite rule preserves the smooth-test formulation. -/
theorem asymptotic_of_tests (C : ClassicalRule P)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h))
    (h : ∀ i, ∃ a r, C.ClassicalExpansion i f a r ∧ Coefficients.ChartTest P i q a) :
    C.truncate.AsymptoticQuantization f q := by
  refine ⟨hs,le_rfl,fun i => ?_⟩
  obtain ⟨a,r,ha,ht⟩ := h i
  obtain ⟨b,hb,hb'⟩ := ha.truncate_test ht
  exact ⟨_,b,r,hb,hb'⟩

end ClassicalRule

end BerryTabor.Canonical.Unity
