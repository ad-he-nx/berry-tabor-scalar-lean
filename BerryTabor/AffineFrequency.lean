module

public import BerryTabor.MatchingFrequency

@[expose] public section


/-! # The nondegenerate Hessian condition is independent of the action chart -/
noncomputable section
namespace BerryTabor.Probe.Jets
open Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {f g : Action d → ℝ} {x : Action d}
    (L : Action d ≃L[ℝ] Action d) (v : Action d)

def linearTranspose : Action d →L[ℝ] Action d :=
  (Matrix.toLin' (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).transpose).toContinuousLinearMap

def change (x : Action d) := L x + v

theorem affine_derivative (x : Action d) :
    HasFDerivAt (change L v) (L : Action d →L[ℝ] Action d) x :=
  L.toContinuousLinearMap.hasFDerivAt.add_const v

theorem affine_frequency (hf : ContDiff ℝ ∞ f) :
    frequency (f ∘ change L v) = linearTranspose L ∘ frequency f ∘ change L v := by
  funext y i
  have he : fderiv ℝ (f ∘ change L v) y =
      (fderiv ℝ f (change L v y)).comp L.toContinuousLinearMap :=
    (((hf.differentiable (by simp) _).hasFDerivAt).comp y (affine_derivative L v y)).fderiv

  have hs (w : Action d) : (∑ j, w j • (Pi.single j (1:ℝ) : Action d)) = w := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  unfold frequency part
  rw [he,ContinuousLinearMap.comp_apply,Function.comp_apply,Function.comp_apply]
  let w := L (Pi.single i 1)
  change fderiv ℝ f (change L v y) w = (Matrix.toLin'
    (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).transpose _ ) i
  rw [← hs w, map_sum,Matrix.toLin'_apply]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,LinearMap.toMatrix'_apply,
    map_smul, smul_eq_mul]
  rfl

theorem det_nonzero :
    LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 :=
  isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det _).mp
    ((Module.End.isUnit_iff _).mpr L.bijective))

theorem transpose_nonzero :
    LinearMap.det (linearTranspose L).toLinearMap ≠ 0 := by
  change LinearMap.det (Matrix.toLin' (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).transpose) ≠ 0
  rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin',Matrix.det_transpose,
    LinearMap.det_toMatrix']
  exact det_nonzero L

end BerryTabor.Probe.Jets
