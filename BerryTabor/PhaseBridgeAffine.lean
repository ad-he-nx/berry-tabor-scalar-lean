module

public import BerryTabor.PhaseBridgeHessian

@[expose] public section


/-! # Affine reparametrization for the transverse Morse problem -/

noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → ℝ} {a : V} {g : W → ℝ} (e : W ≃L[ℝ] V)

theorem shift_derivative (hf : DifferentiableAt ℝ f a)
    (hg : g =ᶠ[𝓝 0] fun y => f (a + e y)) :
    fderiv ℝ g 0 = (fderiv ℝ f a).comp e.toContinuousLinearMap := by
  let i (x : W) := a + e x
  have hi : HasFDerivAt i e.toContinuousLinearMap 0 :=
    (e.toContinuousLinearMap.hasFDerivAt).const_add a
  have hz : i 0 = a := by simp [i]
  have h : HasFDerivAt f (fderiv ℝ f a) (i 0) := by rw [hz]; exact hf.hasFDerivAt
  exact ((h.comp 0 hi).congr_of_eventuallyEq hg).fderiv

theorem shift_hessian (hf : ContDiff ℝ ∞ f)
    (hg : g =ᶠ[𝓝 0] fun y => f (a + e y)) (v w : W) :
    fderiv ℝ (fderiv ℝ g) 0 v w = fderiv ℝ (fderiv ℝ f) a (e v) (e w) := by
  let i (x : W) := a + e x
  have hi (x : W) : HasFDerivAt i e.toContinuousLinearMap x :=
    (e.toContinuousLinearMap.hasFDerivAt).const_add a
  have hz : i 0 = a := by simp [i]
  let R : (V →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ W V ℝ).flip e.toContinuousLinearMap
  have he : fderiv ℝ g =ᶠ[𝓝 0] R ∘ (fderiv ℝ f ∘ i) := by
    filter_upwards [eventually_eventually_nhds.mpr hg] with x hx
    exact ((((hf.differentiable (by simp) (i x)).hasFDerivAt).comp x (hi x)).congr_of_eventuallyEq hx).fderiv
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (i 0)).hasFDerivAt
  have hr := R.hasFDerivAt (x := fderiv ℝ f (i 0))
  have hk := (HasFDerivAt.comp (G := W →L[ℝ] ℝ) 0 hr (hd.comp 0 (hi 0))).congr_of_eventuallyEq he
  rw [hk.fderiv, hz]
  rfl

theorem shift_half [FiniteDimensional ℝ W] (hf : ContDiff ℝ ∞ f)
    (hg : g =ᶠ[𝓝 0] fun y => f (a + e y))
    (hi : ∃ D : V ≃L[ℝ] (V →L[ℝ] ℝ), D.toContinuousLinearMap =
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) a) :
    ∃ H : W ≃L[ℝ] (W →L[ℝ] ℝ), H.toContinuousLinearMap =
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ g) 0 := by
  obtain ⟨D,hD⟩ := hi
  apply half_equiv
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply e.injective
  apply D.injective
  rw [map_zero,map_zero]
  change D.toContinuousLinearMap (e v) = 0
  rw [hD]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := e.surjective x
  change (1/2 : ℝ) * (fderiv ℝ (fderiv ℝ f) a (e v) (e w)) = 0
  rw [← shift_hessian e hf hg,hv,zero_apply,mul_zero]

end BerryTabor.Canonical.PhaseBridge
