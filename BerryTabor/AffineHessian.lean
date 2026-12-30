module

public import BerryTabor.AffineFrequency

@[expose] public section


/-! # Affine transition formula for a local representative of the Hamiltonian -/
noncomputable section
namespace BerryTabor.Probe.Jets
open Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {f g : Action d → ℝ} {x : Action d}
    (L : Action d ≃L[ℝ] Action d) (v : Action d)

theorem hessian_of_change (hf : ContDiff ℝ ∞ f)
    (hr : (hessian f (change L v x)).det ≠ 0) :
    (hessian (f ∘ change L v) x).det ≠ 0 := by
  have hc : ContDiff ℝ ∞ (change L v) := L.contDiff.add contDiff_const
  have he := (linearTranspose L).hasFDerivAt.comp x
    ((((smooth_frequency hf).differentiable (by simp) _).hasFDerivAt).comp x
      (affine_derivative L v x))
  rw [← frequency_det (hf.comp hc),affine_frequency L v hf,he.fderiv]
  change LinearMap.det ((linearTranspose L).toLinearMap.comp
    ((fderiv ℝ (frequency f) (change L v x)).toLinearMap.comp L.toLinearEquiv.toLinearMap)) ≠ 0
  rw [LinearMap.det_comp,LinearMap.det_comp,frequency_det hf]
  exact mul_ne_zero (transpose_nonzero L) (mul_ne_zero hr (det_nonzero L))

theorem hessian_germ (hf : ContDiff ℝ ∞ f) (he : g =ᶠ[𝓝 x] f ∘ change L v)
    (hr : (hessian f (change L v x)).det ≠ 0) : (hessian g x).det ≠ 0 := by
  have hh : hessian g x = hessian (f ∘ change L v) x := by
    ext i j
    exact (part_eq i (part_eq j he)).eq_of_nhds
  rw [hh]
  exact hessian_of_change L v hf hr

end BerryTabor.Probe.Jets
