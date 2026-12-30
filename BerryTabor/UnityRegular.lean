module

public import BerryTabor.UnityMomentum

@[expose] public section


/-! # The mixed pair and regularity required by the Fourier estimates -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

namespace SymbolEstimates
variable (ha : SymbolEstimates a f r)


theorem mixedAt (n : ℕ) : ha.classical.MixedAt n := by
  obtain ⟨C,hC,hc⟩ := ha.momentum
  obtain ⟨D,hD,hd⟩ := ha.mixed n
  rw [ha.on_zero] at hd
  refine ⟨(C+D)*directCost d,mul_nonneg (add_nonneg hC hD) (directCost_pos d).le,?_⟩
  intro t y
  let g (ξ) := asAngular f ξ t
  let u := spatialDerivative n (asAngular f) y
  have hg : Differentiable ℝ g := (hc t).1
  have hu : Differentiable ℝ u := (hd y).1
  change Differentiable ℝ (fun ξ => (g ξ,u ξ)) ∧ ∀ ξ,
    ‖fderiv ℝ (fun η => (g η,u η)) ξ‖ ≤ (C+D)*directCost d*level (symbolWeight r) 1 ξ
  refine ⟨hg.prodMk hu,?_⟩
  intro ξ
  rw [((hg ξ).hasFDerivAt.prodMk (hu ξ).hasFDerivAt).fderiv]
  have hw := symbolWeight_pos (r-1) ξ
  have hs : (C+D) * symbolWeight (r-1) ξ ≤ (C+D)*directCost d*level (symbolWeight r) 1 ξ :=
    (mul_le_mul_of_nonneg_left (reduced_weight r ξ) (add_nonneg hC hD)).trans_eq
      (mul_assoc _ _ _).symm
  refine le_trans ?_ hs
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.prod_apply,Prod.norm_def]
  apply max_le
  · have hh := ((hc t).2 ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hw.le)
    exact ((fderiv ℝ g ξ).le_opNorm x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  · have hh := ((hd y).2 ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hw.le)
    exact ((fderiv ℝ u ξ).le_opNorm x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

theorem regular : ha.classical.Regular := fun n => ⟨ha.mixedAt n,ha.uniform n⟩

end SymbolEstimates
end BerryTabor.Toroidal.FourierLocal
