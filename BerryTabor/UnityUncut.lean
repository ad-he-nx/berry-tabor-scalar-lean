module

public import BerryTabor.UnityPhysicalEstimates

@[expose] public section


/-!
# Elliptic quantization from one symbol per base chart

The uncut left symbol is fixed independently of the localization. Only
its Taylor coefficients, not its values at positive h, are constrained by
the scalar differential rule. A pair of nested spatial cutoffs tests the
physical operator. Arbitrary bounded errors of the prescribed order are
allowed in this test.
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

/-- Taylor coefficients on the original chart, before multiplication by
a spatial output cutoff. -/
structure ChartTaylor (C : Coefficients P k N) (f : X → ℝ)
    (i : I) (a : ℝ → PhasePoint d → ℂ) : Prop where
  top : ∀ w : PhasePoint d, w.1 ∈ (P.chart i).e.target →
    a 0 w = (f (P.physical i w) : ℂ)
  lower : ∀ j : Fin N, ∀ w : PhasePoint d, w.1 ∈ (P.chart i).e.target →
    C.lower i j (w,Division.Field.field k (f ∘ P.physical i) w) =
      ((j.val+1).factorial : ℝ)⁻¹ • iteratedDeriv (j.val+1) (fun h => a h w) 0

/-- All compactly supported tests are made against the same chart symbol. -/
def ChartAction (P : CotangentAtlas m d X I) (i : I)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (a : ℝ → PhasePoint d → ℂ) :=
  ∀ ρ χ : Plane.Cut (E d), tsupport χ.val ⊆ (P.chart i).e.target →
    (∀ x ∈ tsupport ρ.val, χ.val =ᶠ[𝓝 x] 1) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ R : PhysicalSpace d →L[ℂ] Lp ℂ 2 m,
        ‖R‖ ≤ B*h^accuracy d ∧
        Plane.LocalEquation (P.raw i) q ρ h (outputSymbol χ a h) R

structure ChartQuantization (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  order : accuracy d ≤ N+1
  chart : ∀ i : I, ∃ (a : ℝ → PhasePoint d → ℂ) (r : ℝ),
    PhysicalClass (P.chart i).e.target a r ∧ C.ChartTaylor f i a ∧ ChartAction P i q a

omit [BorelSpace M] in
theorem ChartTaylor.localized (ht : C.ChartTaylor f W.i a) :
    C.Taylor W f (outputSymbol W.outerCut a) where
  top := by
    funext w
    by_cases hw : w.1 ∈ tsupport W.outerCut.val
    · rw [leading,outputSymbol,ht.top _ (W.outer (W.outer_supported hw))]
    simp [leading,outputSymbol,image_eq_zero_of_notMem_tsupport hw]
  rest j := by
    funext w
    change (W.outerCut.val w.1:ℂ) * _ = _ • iteratedDeriv _
      ((W.outerCut.val w.1:ℂ) • (fun h => a h w)) 0
    rw [iteratedDeriv_const_smul_field (W.outerCut.val w.1:ℂ) (fun h => a h w)]
    by_cases hw : w.1 ∈ tsupport W.outerCut.val
    · rw [ht.lower _ _ (W.outer (W.outer_supported hw))]
      simp only [Complex.real_smul,smul_eq_mul]; ring
    simp [image_eq_zero_of_notMem_tsupport hw]

theorem ChartAction.localized (ha : ChartAction P W.i q a) :
    LocalAction W q (outputSymbol W.outerCut a) := by
  refine ⟨⟨_,W.outerCut.compact,W.outer_supported,.of_forall fun _ x hx ξ => ?_⟩,
    ha W.ρ W.outerCut (W.outer_supported.trans W.outer) ?_⟩
  · simp [outputSymbol,image_eq_zero_of_notMem_tsupport hx]
  intro x hx
  exact (Plane.cut_exists W.ρ.compact W.opened W.inner).choose_spec.2 x hx

theorem ChartQuantization.classical (hq : C.ChartQuantization f q) :
    C.ClassicalQuantization f q := by
  refine ⟨hq.self,hq.order,fun W => ?_⟩
  obtain ⟨a,r,hs,ht,he⟩ := hq.chart W.i
  exact ⟨_,r,hs.window,ht.localized,he.localized⟩

theorem ChartQuantization.joint (hq : C.ChartQuantization f q) :
    C.JointQuantization f q := hq.classical.joint

end Coefficients
end BerryTabor.Canonical.Unity
