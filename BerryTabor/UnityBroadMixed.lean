module

public import BerryTabor.UnityBroadAngular

@[expose] public section


/-! # Uniform mixed derivative estimates at positive h -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

namespace BroadEstimates
variable (ha : BroadEstimates a f r)


include ha

theorem momentum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ t, Differentiable ℝ (fun ξ => a h ξ t) ∧
      ∀ ξ, ‖fderiv ℝ (fun η => a h η t) ξ‖ ≤ C * symbolWeight (r-1) ξ := by
  obtain ⟨C,hC,hc⟩ := ha.mixed 0
  refine ⟨C,hC,?_⟩
  apply Eventually.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  filter_upwards [hc] with h hh t
  obtain ⟨y,rfl⟩ := project_surjective d t
  let L := continuousMultilinearCurryFin0 ℝ (Point d) ℂ
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap
  have he : (fun ξ => a h ξ (project y)) = A ∘ spatialDerivative 0 (a h) y := by
    funext ξ
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := a h ξ ∘ project) (x := y) 0).symm
  have hs := (hh y).1
  rw [he]
  refine ⟨A.differentiable.comp hs,fun ξ => ?_⟩
  rw [(A.hasFDerivAt.comp ξ (hs ξ).hasFDerivAt).fderiv]
  have hw := symbolWeight_pos (r-1) ξ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.comp_apply,show ∀ z, ‖A z‖ = ‖z‖ from L.norm_map]
  exact ((fderiv ℝ (spatialDerivative 0 (a h) y) ξ).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((hh y).2 ξ) (norm_nonneg _))

omit ha in
def pair (n : ℕ) (u : Point d → Angle d → ℂ) (t : Angle d) (y ξ : Point d) :
    Classical.AngularPair d n :=
  (u ξ t,iteratedFDeriv ℝ n (u ξ ∘ project) y)

theorem mixedAt (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t y,
      Differentiable ℝ (pair n (a h) t y) ∧
      ∀ ξ, ‖fderiv ℝ (pair n (a h) t y) ξ‖ ≤ D * level (symbolWeight r) 1 ξ := by
  obtain ⟨C,hC,hc⟩ := ha.momentum
  obtain ⟨D,hD,hd⟩ := ha.mixed n
  refine ⟨(C+D)*directCost d,mul_nonneg (add_nonneg hC hD) (directCost_pos d).le,?_⟩
  filter_upwards [hc,hd.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with h hc' hd' t y
  let g (ξ) := a h ξ t
  let u := spatialDerivative n (a h) y
  have hg : Differentiable ℝ g := (hc' t).1
  have hu : Differentiable ℝ u := (hd' y).1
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
  · have hh := ((hc' t).2 ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hw.le)
    exact ((fderiv ℝ g ξ).le_opNorm x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  · have hh := ((hd' y).2 ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hw.le)
    exact ((fderiv ℝ u ξ).le_opNorm x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

end BroadEstimates
end BerryTabor.Toroidal.FourierLocal
