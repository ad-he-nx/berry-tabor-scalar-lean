module

public import BerryTabor.UnityCollarJets
public import BerryTabor.DivisionLeftFormula

@[expose] public section


/-!
# Ordinary Kohn–Nirenberg symbols provide the cut plane-wave data

The equation takes an arbitrary test supported in the input patch. The
left symbol may extend to a compact subset of the prescribed collar.
Modulation of the spatial cutoff does not enlarge that spatial support.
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

open Angular Division
variable {k : ℕ} {O : Set (E d)}



theorem localized_support {σ : Plane.Spatial d} (ρ : Plane.Cut (E d))
    (hσ : Function.HasTemperateGrowth σ.val) {K : Set (E d)}
    (hs : ∀ h x ξ, σ.val (h,x,ξ) ≠ 0 → x ∈ K) (h : ℝ) (x ξ : E d)
    (hn : (σ.localized ρ hσ).val (h,x,ξ) ≠ 0) : x ∈ K := by
  by_contra hx
  have hz (t) : σ.val (h,x,t) = 0 := Classical.byContradiction fun ht => hx (hs _ _ _ ht)
  exact hn (by simp [Plane.Spatial.localized,Temp.avg,Temp.raw,Temp.translate,hz])


structure LeftSymbols (P : CotangentAtlas m d X I)
    (Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (H : T → X → ℝ) where
  self : ∀ t, ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q t h)
  dom : ∀ t, SmoothDomain m d (Q t)
  σ : ChartWindow P → T → Plane.Spatial d
  support : ∀ W, ∃ K : Set (E d), IsCompact K ∧ K ⊆ W.O ∧
    ∀ t h x ξ, (σ W t).val (h,x,ξ) ≠ 0 → x ∈ K
  law : ∀ W t, Plane.LeftFormula (P.raw W.i) (Q t) (H t)
    W.ρ (forwardOrder d + loss d) (σ W t)

namespace LeftSymbols
variable (Z : LeftSymbols P Q H)

def collars : ChartCollars P Q H where
  self := Z.self
  dom := Z.dom
  formula W t := (Z.σ W t).localized W.ρ (Z.law W t).growth
  support W := by
    obtain ⟨K,hK,hi,hs⟩ := Z.support W
    exact ⟨K,hK,hi,fun t => localized_support W.ρ
      (Z.law W t).growth (hs t)⟩
  realizes W t := ⟨(Z.law W t).complete,rfl⟩

end LeftSymbols
end BerryTabor.Canonical.Unity
