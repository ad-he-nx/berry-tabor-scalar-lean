module

public import BerryTabor.UnityGradient

@[expose] public section


/-!
# Ordinary symbol estimates for the upper count

For a smooth periodic extension of a local left symbol, require only
the spatial derivatives, their first derivatives in momentum at h = 0,
and one power of h with one order of momentum saved in the remainder.
All estimates use the same positive real elliptic order.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}


def spatialDerivative (n : ℕ) (u : Point d → Angle d → ℂ) (y ξ : Point d) :=
  iteratedFDeriv ℝ n (u ξ ∘ project) y

structure SymbolEstimates (a : ℝ → Point d → Angle d → ℂ)
    (f : Angle d → Point d → ℝ) (r : ℝ) : Prop where
  positive : 0 < r
  initial : ∀ t ξ, a 0 ξ t = (f t ξ : ℂ)
  elliptic : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ t ξ, symbolWeight r ξ ≤ C * (f t ξ + c)
  smooth : ∀ h ξ, ContDiff ℝ ∞ (a h ξ ∘ project)
  derivative : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ξ, ‖spatialDerivative n (a 0) y ξ‖ ≤ C * symbolWeight r ξ
  mixed : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ y, Differentiable ℝ (spatialDerivative n (a 0) y) ∧
      ∀ ξ, ‖fderiv ℝ (spatialDerivative n (a 0) y) ξ‖ ≤ C * symbolWeight (r-1) ξ
  remainder : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ y ξ, ‖spatialDerivative n (a h) y ξ - spatialDerivative n (a 0) y ξ‖ ≤
      h * (C * symbolWeight (r-1) ξ)

namespace SymbolEstimates
variable (ha : SymbolEstimates a f r)

include ha

theorem on_zero : a 0 = asAngular f := funext fun ξ => funext fun t => ha.initial t ξ

theorem uniform (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ UniformAt (symbolWeight r) n D (asAngular f) := by
  obtain ⟨C,hC,hc⟩ := ha.derivative n
  obtain ⟨B,hB,hb⟩ := ha.derivative 0
  rw [← ha.on_zero]
  refine ⟨B+C,add_nonneg hB hC,fun ξ => ⟨ha.smooth 0 ξ,?_,?_⟩⟩
  · intro t
    obtain ⟨y,rfl⟩ := project_surjective d t
    have he := hb y ξ
    rw [spatialDerivative,norm_iteratedFDeriv_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
      (symbolWeight_pos r ξ).le)
  · intro y
    exact (hc y ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB)
      (symbolWeight_pos r ξ).le)

theorem angular_principal : ∃ D : ℝ, 0 ≤ D ∧ AngularBounds (symbolWeight r) D (asAngular f) := by
  obtain ⟨D,hD,h⟩ := ha.uniform (decayOrder d)
  exact ⟨D,hD,fun ξ => (h ξ).1,fun ξ => (h ξ).2.1,fun ξ => (h ξ).2.2⟩

end SymbolEstimates
end BerryTabor.Toroidal.FourierLocal
