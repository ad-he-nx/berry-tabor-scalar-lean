module

public import BerryTabor.UnityUncut

@[expose] public section


/-!
# Uniform symbol estimates with an external semiclassical parameter

No continuity in h is required. We use only the estimates with at most
one momentum derivative. The remaining derivatives need polynomial growth.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}

def frequencyJet (a : ℝ → PhasePoint d → ℂ) (h : ℝ) (i : ℕ) (y ξ : Rare.Box.Point d) :=
  iteratedFDeriv ℝ i (coordinates a h ξ) y

def SeminormBound (r C : ℝ) (a : ℝ → PhasePoint d → ℂ) (h : ℝ) (n : ℕ) :=
  ∀ i ≤ n, ∀ y, Differentiable ℝ (frequencyJet a h i y) ∧
    ∀ ξ, ‖frequencyJet a h i y ξ‖ ≤ C * symbolWeight r ξ ∧
      ‖fderiv ℝ (frequencyJet a h i y) ξ‖ ≤ C * symbolWeight (r-1) ξ

structure UniformSymbol (r : ℝ) (a : ℝ → PhasePoint d → ℂ) : Prop where
  smooth : ∀ᶠ h in 𝓝[≥] 0, HasTemperateGrowth (a h)
  estimate : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[≥] 0, SeminormBound r C a h n

namespace UniformSymbol
variable {h : ℝ}

theorem coord_smooth (ha : HasTemperateGrowth (a h)) (ξ : Rare.Box.Point d) :
    ContDiff ℝ ∞ (coordinates a h ξ) :=
  ha.1.comp ((coord d).symm.contDiff.prodMk contDiff_const)

theorem jet_add (ha : HasTemperateGrowth (a h)) (hb : HasTemperateGrowth (b h))
    (i : ℕ) (y : Rare.Box.Point d) :
    frequencyJet (a+b) h i y = frequencyJet a h i y + frequencyJet b h i y := by
  funext ξ
  have he : coordinates (a+b) h ξ = coordinates a h ξ + coordinates b h ξ := rfl
  rw [frequencyJet,he,iteratedFDeriv_add ((coord_smooth ha ξ).of_le (by simp))
    ((coord_smooth hb ξ).of_le (by simp))]
  rfl

theorem jet_scale (ha : HasTemperateGrowth (a h)) (c : ℝ → ℂ) (i : ℕ) (y : Rare.Box.Point d) :
    frequencyJet (fun h => c h • a h) h i y = c h • frequencyJet a h i y := by
  funext ξ
  have he : coordinates (fun h => c h • a h) h ξ = c h • coordinates a h ξ := rfl
  rw [frequencyJet,he,iteratedFDeriv_const_smul_apply ((coord_smooth ha ξ).of_le (by simp)).contDiffAt]
  rfl

end UniformSymbol
end BerryTabor.Canonical.Unity
