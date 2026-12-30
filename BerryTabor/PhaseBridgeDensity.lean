module

public import BerryTabor.PhaseBridgeChain
public import BerryTabor.PhaseBridgeSigned
public import BerryTabor.PhaseBridgeScale
public import BerryTabor.BilinearSplit

@[expose] public section


/-! # The exact scalar Jacobian of any admissible transverse Morse chart -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

theorem form_deriv (σ : Fin m → ℝ) (x : E m) :
    fderiv ℝ (Stationary.form σ) x = (2:ℝ) • innerSL ℝ (diagonal σ x) := by
  have hh := (diagonal σ).hasFDerivAt (x := x)
  have he := hh.inner ℝ (hasFDerivAt_id x)
  rw [show Stationary.form σ = fun v => ⟪diagonal σ v,id v⟫ from funext (form_inner σ),he.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change ⟪diagonal σ x,v⟫ + ⟪diagonal σ v,x⟫ = (2:ℝ) * ⟪diagonal σ x,v⟫
  rw [diag_symm σ v x,real_inner_comm (diagonal σ x) v]
  ring

theorem form_second (σ : Fin m → ℝ) (x y : E m) :
    fderiv ℝ (fderiv ℝ (Stationary.form σ)) 0 x y = 2 * ⟪diagonal σ x,y⟫ := by
  let L : E m →L[ℝ] E m →L[ℝ] ℝ := (2:ℝ) • (innerSL ℝ).comp (diagonal σ)
  have he : fderiv ℝ (Stationary.form σ) = L := funext (form_deriv σ)
  rw [he,L.hasFDerivAt.fderiv]
  rfl

theorem jacobian_formula {f : E m → ℝ} (c : Morse.Chart f)
    (hf : ContDiff ℝ ∞ f) (hz : fderiv ℝ f 0 = 0)
    (A : E m →L[ℝ] E m)
    (h : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 x y = 2 * ⟪A x,y⟫) :
    (c.density 0)^2 * |A.det| = 1 := by
  refine congruence_abs c.q c.signs A (fderiv ℝ c.e 0) ?_
  intro v w
  have he := second_in_chart c hf hz v w
  rw [form_second,h] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he.symm

theorem split_inner (x y : E (m+m)) :
    pair (Bilinear.split m x) (Bilinear.split m y) = ⟪x,y⟫ := by
  rw [← (Bilinear.perm m).inner_map_map x y,WithLp.prod_inner_apply]
  rfl

theorem coordinates {f : E (m+m) → ℝ} (c : Morse.Chart f)
    (hf : ContDiff ℝ ∞ f) (hz : fderiv ℝ f 0 = 0)
    (A : E m × E m →L[ℝ] E m × E m)
    (h : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 x y =
      2 * pair (A (Bilinear.split m x)) (Bilinear.split m y)) :
    (c.density 0)^2 * |A.det| = 1 := by
  let e := Bilinear.split m
  let B := e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)
  have hd : B.det = A.det := LinearMap.det_conj A.toLinearMap e.symm.toLinearEquiv
  rw [← hd]
  refine jacobian_formula c hf hz B ?_
  intro x y
  rw [h,← split_inner (B x) y]
  change 2 * pair (A (e x)) (e y) = 2 * pair (e (e.symm (A (e x)))) (e y)
  rw [e.apply_symm_apply]

end BerryTabor.Canonical.PhaseBridge
