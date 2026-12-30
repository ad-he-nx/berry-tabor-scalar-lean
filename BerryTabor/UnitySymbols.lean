module

public import BerryTabor.UnityRaw
public import BerryTabor.UnityFamily

@[expose] public section


/-!
# Specifying local symbols before any action maps or cutoffs

The ordinary complete symbol is prescribed on plane waves multiplied
by arbitrary smooth spatial cutoffs. The coefficients have spatial
support in the support of the input cutoff. The extracted symbol of
each chosen panel is exactly the same prescribed formula.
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


structure ChartSymbols (P : CotangentAtlas m d X I)
    (Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (H : T → X → ℝ) where
  self : ∀ t, ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q t h)
  dom : ∀ t, SmoothDomain m d (Q t)
  formula : I → Plane.Cut (E d) → T → Plane.Spatial d
  support : ∀ i ρ t h x ξ, (formula i ρ t).val (h,x,ξ) ≠ 0 → x ∈ tsupport ρ.val
  realizes : ∀ i (ρ : Plane.Cut (E d)), tsupport ρ.val ⊆ (P.chart i).e.target → ∀ t,
    ∃ B : Plane.Complete (P.raw i) (Q t) (H t) ρ (forwardOrder d + loss d),
      B.B = formula i ρ t

namespace ChartSymbols
variable (Z : ChartSymbols P Q H) [Fintype J] (R : Rack P J)

theorem measured (i : J) (ρ : Plane.Cut (E d)) (hi : tsupport ρ.val ⊆ R.openUnit i) (t : T) :
    ∃ B : Plane.Complete (R.collar i).source (Q t) (H t) ρ (forwardOrder d + loss d),
      B.B = Z.formula (R.cover.label i) ρ t := by
  obtain ⟨B,hB⟩ := Z.realizes (R.cover.label i) ρ (fun _ hx => (hi hx).1) t
  have ha (h : ℝ) (x ξ : E d) (hn : (Plane.bump ρ).val (h,x,ξ) ≠ 0) : x ∈ R.openUnit i :=
    hi (subset_closure (show ρ.val x ≠ 0 by simpa [Plane.bump] using hn))
  have hb (h : ℝ) (x ξ : E d) (hn : B.B.val (h,x,ξ) ≠ 0) : x ∈ R.openUnit i := by
    rw [hB] at hn
    exact hi (Z.support _ _ _ _ _ _ hn)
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

def familyFor (tube : Set (E d) → Set X)
    (ht : ∀ L ⊆ D, IsCompact L → A.tube L ⊆ tube L) :
    Quantization (A.sourcesFor R tube ht) Q H where
  self := Z.self
  dom t i := (R.collar i).domain (Z.dom t)
  O := R.openUnit
  opened := R.openUnit_open
  contains i x h := by
    change A.q (R.cover.label i) x.val ∈ R.openUnit i
    rw [A.position]
    exact R.openUnit_contains h
  formula i ρ _ := Z.formula (R.cover.label i) ρ
  realizes := Z.measured R

def family : Quantization (A.sources R) Q H :=
  Z.familyFor R A A.tube (fun _ _ _ => Subset.rfl)

end ChartSymbols
end BerryTabor.Canonical.Unity
