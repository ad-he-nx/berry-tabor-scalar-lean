module

public import BerryTabor.UnityRegular

@[expose] public section


/-!
# The lower-order symbol

Dividing the raw remainder by h loses no angular regularity. At h = 0
the chosen quotient can be set to zero.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

namespace SymbolEstimates
variable (ha : SymbolEstimates a f r)


def residual (a : ℝ → Point d → Angle d → ℂ) (h : ℝ) (ξ : Point d) (t : Angle d) :=
  h⁻¹ • (a h ξ t - a 0 ξ t)

theorem total : (fun h => ha.classical.total (residual a h) h) = a := by
  funext h ξ t
  change (f t ξ:ℂ) + (h:ℂ) * residual a h ξ t = a h ξ t
  rw [← ha.initial,residual,Complex.real_smul,Complex.ofReal_inv]
  by_cases hh : h = 0
  · simp [hh]
  rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh),one_mul]
  exact add_sub_cancel _ _

include ha

theorem residual_smooth (h : ℝ) (ξ : Point d) :
    ContDiff ℝ ∞ (residual a h ξ ∘ project) :=
  ((ha.smooth h ξ).sub (ha.smooth 0 ξ)).const_smul h⁻¹

theorem residual_derivative (n : ℕ) (h : ℝ) (y ξ : Point d) :
    spatialDerivative n (residual a h) y ξ =
      h⁻¹ • (spatialDerivative n (a h) y ξ - spatialDerivative n (a 0) y ξ) := by
  have hh : ContDiff ℝ n (a h ξ ∘ project) := (ha.smooth h ξ).of_le (by simp)
  have hz : ContDiff ℝ n (a 0 ξ ∘ project) := (ha.smooth 0 ξ).of_le (by simp)
  let g := a h ξ ∘ project - a 0 ξ ∘ project
  have hg : ContDiff ℝ n g := hh.sub hz
  change iteratedFDeriv ℝ n (h⁻¹ • g) y = _
  rw [iteratedFDeriv_const_smul_apply hg.contDiffAt]
  unfold g
  rw [iteratedFDeriv_sub hh hz]
  rfl

theorem residual_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ y ξ, ‖spatialDerivative n (residual a h) y ξ‖ ≤ C * level (symbolWeight r) 1 ξ := by
  obtain ⟨C,hC,hc⟩ := ha.remainder n
  refine ⟨C * directCost d,mul_nonneg hC (directCost_pos d).le,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  intro y ξ
  rw [ha.residual_derivative,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp]
  exact (hh y ξ).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (reduced_weight r ξ) hC).trans_eq (mul_assoc _ _ _).symm) hp.le)

theorem lower : ha.classical.Lower (residual a) := by
  intro n
  obtain ⟨C,hC,hc⟩ := ha.residual_bound n
  obtain ⟨B,hB,hb⟩ := ha.residual_bound 0
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [hc,hb] with h hc' hb'
  intro ξ
  have hp := (symbolWeight_temperate d ha.positive.le).reduced.pos ξ
  refine ⟨ha.residual_smooth h ξ,?_,?_⟩
  · intro t
    obtain ⟨y,rfl⟩ := project_surjective d t
    have hu := hb' y ξ
    rw [spatialDerivative,norm_iteratedFDeriv_zero] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hp.le)
  · intro y
    exact (hc' y ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hp.le)

theorem angular : ∃ (p : Point d → ℝ) (C : ℝ), Temperate p ∧ 0 ≤ C ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, AngularBounds p C (a h) := by
  obtain ⟨C,hC,hc⟩ := ha.classical.total_bound ha.lower
  refine ⟨ha.classical.weight,C,ha.classical.temperate,hC,?_⟩
  change ∀ᶠ h : ℝ in 𝓝[>] 0, AngularBounds (symbolWeight r) C (a h)
  rw [← ha.total]
  exact hc

end SymbolEstimates
end BerryTabor.Toroidal.FourierLocal
