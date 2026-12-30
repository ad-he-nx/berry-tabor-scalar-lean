module

public import BerryTabor.UnityEstimates

@[expose] public section


/-!
# Elliptic estimates with a same-order h correction

The remainder is small in h with the original momentum order. All
momentum derivatives used below are those of the full symbol. They
are estimated independently of the size of the remainder.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}


structure BroadEstimates (a : ℝ → Point d → Angle d → ℂ)
    (f : Angle d → Point d → ℝ) (r : ℝ) : Prop where
  positive : 0 < r
  initial : ∀ t ξ, a 0 ξ t = (f t ξ : ℂ)
  elliptic : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ t ξ, symbolWeight r ξ ≤ C * (f t ξ + c)
  smooth : ∀ᶠ h : ℝ in 𝓝[≥] 0, ∀ ξ, ContDiff ℝ ∞ (a h ξ ∘ project)
  derivative : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ y ξ, ‖spatialDerivative n (a h) y ξ‖ ≤ C * symbolWeight r ξ
  mixed : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0,
    ∀ y, Differentiable ℝ (spatialDerivative n (a h) y) ∧
      ∀ ξ, ‖fderiv ℝ (spatialDerivative n (a h) y) ξ‖ ≤ C * symbolWeight (r-1) ξ
  remainder : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ y ξ, ‖spatialDerivative n (a h) y ξ - spatialDerivative n (a 0) y ξ‖ ≤
      h * (C * symbolWeight r ξ)

namespace BroadEstimates
variable (ha : BroadEstimates a f r)

include ha in
theorem frozen : SymbolEstimates (fun _ => a 0) f r where
  positive := ha.positive
  initial := ha.initial
  elliptic := ha.elliptic
  smooth _ := ha.smooth.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  derivative n := by
    obtain ⟨C,hC,hc⟩ := ha.derivative n
    exact ⟨C,hC,hc.self_of_nhdsWithin (mem_Ici.mpr le_rfl)⟩
  mixed n := by
    obtain ⟨C,hC,hc⟩ := ha.mixed n
    exact ⟨C,hC,hc.self_of_nhdsWithin (mem_Ici.mpr le_rfl)⟩
  remainder n := ⟨0,le_rfl,.of_forall fun _ _ _ => by simp⟩

def classical : Classical d := ha.frozen.classical

theorem regular : ha.classical.Regular := ha.frozen.regular

theorem total : (fun h => ha.classical.total (SymbolEstimates.residual a h) h) = a := by
  funext h ξ t
  change (f t ξ:ℂ) + (h:ℂ) * SymbolEstimates.residual a h ξ t = a h ξ t
  rw [← ha.initial,SymbolEstimates.residual,Complex.real_smul,Complex.ofReal_inv]
  by_cases hh : h = 0
  · simp [hh]
  rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh),one_mul]
  exact add_sub_cancel _ _

end BroadEstimates
end BerryTabor.Toroidal.FourierLocal
