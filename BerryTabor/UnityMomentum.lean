module

public import BerryTabor.UnitySymbolBounds

@[expose] public section


/-! # Momentum derivatives from the mixed bounds of the raw symbol -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

namespace SymbolEstimates
variable (ha : SymbolEstimates a f r)


include ha in
theorem momentum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Differentiable ℝ (fun ξ => asAngular f ξ t) ∧
      ∀ ξ, ‖fderiv ℝ (fun η => asAngular f η t) ξ‖ ≤ C * symbolWeight (r-1) ξ := by
  obtain ⟨C,hC,hc⟩ := ha.mixed 0
  rw [← ha.on_zero]
  refine ⟨C,hC,fun t => ?_⟩
  obtain ⟨y,rfl⟩ := project_surjective d t
  let L := continuousMultilinearCurryFin0 ℝ (Point d) ℂ
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap
  have he : (fun ξ => a 0 ξ (project y)) = A ∘ spatialDerivative 0 (a 0) y := by
    funext ξ
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := a 0 ξ ∘ project) (x := y) 0).symm
  have hs := (hc y).1
  rw [he]
  refine ⟨A.differentiable.comp hs,fun ξ => ?_⟩
  rw [(A.hasFDerivAt.comp ξ (hs ξ).hasFDerivAt).fderiv]
  have hw := symbolWeight_pos (r-1) ξ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.comp_apply,show ∀ z, ‖A z‖ = ‖z‖ from L.norm_map]
  exact ((fderiv ℝ (spatialDerivative 0 (a 0) y) ξ).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((hc y).2 ξ) (norm_nonneg _))

include ha in
theorem gradient (t : Angle d) : Gradient (symbolWeight r) (f t) := by
  obtain ⟨C,hC,hc⟩ := ha.momentum
  let g (ξ) := asAngular f ξ t
  have hg : Differentiable ℝ g := (hc t).1
  have he : f t = Complex.reCLM ∘ g := rfl
  rw [he]
  refine ⟨Complex.reCLM.differentiable.comp hg,C,hC,fun ξ => ?_⟩
  rw [(Complex.reCLM.hasFDerivAt.comp ξ (hg ξ).hasFDerivAt).fderiv]
  have hw := symbolWeight_pos r ξ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.comp_apply,Real.norm_eq_abs]
  have hh : symbolWeight (r-1) ξ ≤ symbolWeight r ξ :=
    Real.rpow_le_rpow_of_exponent_le (bracket_one ξ) (sub_le_self r zero_le_one)
  exact (Complex.abs_re_le_norm _).trans (((fderiv ℝ g ξ).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (((hc t).2 ξ).trans (mul_le_mul_of_nonneg_left hh hC))
      (norm_nonneg _)))

def classical : Classical d where
  val := f
  weight := symbolWeight r
  temperate := symbolWeight_temperate d ha.positive.le
  elliptic := ha.elliptic
  proper := by
    obtain ⟨C,c,hC,_,he⟩ := ha.elliptic
    exact fun t => proper_of_elliptic ha.positive hC.le (he t)
  gradient := ha.gradient
  weight_gradient := symbolWeight_gradient d ha.positive.le
  angular := ha.angular_principal

end SymbolEstimates
end BerryTabor.Toroidal.FourierLocal
