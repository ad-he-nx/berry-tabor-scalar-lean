module

public import BerryTabor.UnityBroadCalculus
public import BerryTabor.DivisionEuclidean

@[expose] public section


/-!
# Euclidean estimates on a local complete symbol

Quantitative bounds are in ordinary linear coordinates. Only the reality
and ellipticity of the principal symbol are local. The other estimates
apply to the full spatially cut off complete symbol.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

open Stationary
variable {q : ℝ → E d → E d → ℂ} {O V : Set (E d)} {o : Point d}


def inCoordinates (q : ℝ → E d → E d → ℂ) (h : ℝ) (ξ y : Point d) :=
  q h ((coord d).symm ξ) ((coord d).symm y)

structure EuclideanBounds (q : ℝ → E d → E d → ℂ) (r : ℝ) : Prop where
  smooth : ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ContDiff ℝ ∞ (fun z : Point d × Point d => inCoordinates q h z.1 z.2)
  derivative : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ ξ y, ‖iteratedFDeriv ℝ n (inCoordinates q h ξ) y‖ ≤ C * symbolWeight r ξ
  variation : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ ξ η, ‖η-ξ‖ ≤ 1 → ∀ y, ‖iteratedFDeriv ℝ n
      (inCoordinates q h η - inCoordinates q h ξ) y‖ ≤
      C * symbolWeight (r-1) ξ * ‖η-ξ‖
  remainder : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ ξ y, ‖iteratedFDeriv ℝ n (inCoordinates q h ξ - inCoordinates q 0 ξ) y‖ ≤
      h * (C * symbolWeight r ξ)

structure EuclideanEstimates (q : ℝ → E d → E d → ℂ) (O : Set (E d)) (r : ℝ) : Prop
    extends EuclideanBounds q r where
  positive : 0 < r
  real : ∀ x ∈ O, ∀ ξ, (q 0 ξ x).im = 0
  elliptic : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ x ∈ O, ∀ ξ, symbolWeight r (coord d ξ) ≤ C * ((q 0 ξ x).re + c)

end BerryTabor.Toroidal.FourierLocal
