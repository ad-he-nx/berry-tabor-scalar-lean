module

public import BerryTabor.PhaseBridgeAffine

@[expose] public section


/-! # Phase normalization from 2π to π in the stationary phase library -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {a : V}

theorem scaled_deriv (hf : ContDiff ℝ ∞ f) (x : V) :
    fderiv ℝ (fun y => 2 * f y) x = (2 : ℝ) • fderiv ℝ f x :=
  ((hf.differentiable (by simp) x).hasFDerivAt.const_mul 2).fderiv

theorem scaled_half [FiniteDimensional ℝ V] (hf : ContDiff ℝ ∞ f)
    (hi : ∃ D : V ≃L[ℝ] (V →L[ℝ] ℝ), D.toContinuousLinearMap =
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) a) :
    ∃ H : V ≃L[ℝ] (V →L[ℝ] ℝ), H.toContinuousLinearMap =
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ (fun y => 2 * f y)) a := by
  obtain ⟨D,hD⟩ := hi
  have he : fderiv ℝ (fun y => 2 * f y) = fun v => (2 : ℝ) • fderiv ℝ f v :=
    funext (scaled_deriv hf)
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) a).hasFDerivAt
  have hh : fderiv ℝ (fderiv ℝ (fun y => 2 * f y)) a =
      (2 : ℝ) • fderiv ℝ (fderiv ℝ f) a := by
    rw [he]; exact (hd.const_smul (2 : ℝ)).fderiv
  apply half_equiv
  rw [hh]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change (2 : ℝ) • fderiv ℝ (fderiv ℝ f) a v = 0 at hv
  have hv' := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  apply D.injective
  rw [map_zero]
  change D.toContinuousLinearMap v = 0
  rw [hD,smul_apply,hv',smul_zero]

end BerryTabor.Canonical.PhaseBridge
