module

public import BerryTabor.CubeJets
public import BerryTabor.RareBlock

@[expose] public section


/-!
# Parameter derivatives of a smooth joint function

Holding the action fixed restricts the total derivative to a coordinate
subspace. This operation is linear and contractive. The same calculation
bounds second parameter derivatives and differences of first derivatives.
-/

noncomputable section

namespace BerryTabor.Matching.Parameter

open MeasureTheory Set Topology Filter
open scoped ContDiff

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def restrict (X W : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ W (X × W) ℝ).flip (ContinuousLinearMap.inr ℝ X W)

theorem contract (T : (X × W) →L[ℝ] ℝ) : ‖restrict X W T‖ ≤ ‖T‖ :=
  (T.opNorm_comp_le (ContinuousLinearMap.inr ℝ X W)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _))

theorem restrict_norm : ‖restrict X W‖ ≤ 1 :=
  (restrict X W).opNorm_le_bound zero_le_one fun T => by rw [one_mul]; exact contract T

variable {f : X × W → ℝ}

theorem insert_parameter (x : X) (w : W) :
    HasFDerivAt (fun v => (x,v)) (ContinuousLinearMap.inr ℝ X W) w :=
  (hasFDerivAt_const x w).prodMk (hasFDerivAt_id w)

theorem partial_apply (hf : ContDiff ℝ ∞ f) (x : X) (w : W) :
    fderiv ℝ (fun v => f (x,v)) w = restrict X W (fderiv ℝ f (x,w)) :=
  ((hf.differentiable (by simp) (x,w)).hasFDerivAt.comp w (insert_parameter x w)).fderiv

theorem partial_second (hf : ContDiff ℝ ∞ f) (x : X) (w : W) :
    ‖fderiv ℝ (fderiv ℝ (fun v => f (x,v))) w‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (x,w)‖ := by
  let T := restrict X W
  let J := ContinuousLinearMap.inr ℝ X W
  let D := fderiv ℝ (fderiv ℝ f) (x,w)
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  have he : fderiv ℝ (fun v => f (x,v)) = T ∘ (fderiv ℝ f) ∘ (fun v => (x,v)) :=
    funext (partial_apply hf x)
  rw [he,(T.hasFDerivAt.comp w
    ((hc.differentiable one_ne_zero (x,w)).hasFDerivAt.comp w (insert_parameter x w))).fderiv]
  exact (T.opNorm_comp_le (D.comp J)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) restrict_norm).trans
      ((D.opNorm_comp_le J).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _))))

theorem partial_mixed (hf : ContDiff ℝ ∞ f) (x y : X) (w : W) :
    ‖fderiv ℝ (fun v => f (y,v)) w - fderiv ℝ (fun v => f (x,v)) w‖ ≤
      ‖fderiv ℝ f (y,w) - fderiv ℝ f (x,w)‖ := by
  rw [partial_apply hf,partial_apply hf,← map_sub]
  exact contract _

theorem partial_continuous (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : X × W => fderiv ℝ (fun v => f (z.1,v)) z.2) := by
  simp_rw [partial_apply hf]
  exact (restrict X W).continuous.comp (hf.continuous_fderiv (by simp))

end BerryTabor.Matching.Parameter
