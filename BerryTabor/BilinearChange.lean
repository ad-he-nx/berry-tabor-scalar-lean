module

public import BerryTabor.BilinearShear
public import BerryTabor.RareHadamard
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section


/-! # Exact elimination of nonlinear terms by a smooth translation -/
noncomputable section
namespace BerryTabor.Bilinear
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × E m → ℝ} {a : P × E m × E m → ℂ}

def mean (f : P × E m → ℝ) (u : P × E m) : E m :=
  (InnerProductSpace.toDual ℝ (E m)).symm (Hadamard.quotient f u)

theorem mean_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mean f) :=
  (InnerProductSpace.toDual ℝ (E m)).symm.toContinuousLinearEquiv.contDiff.comp
    (Hadamard.quotient_smooth hf)

omit [FiniteDimensional ℝ P] in
theorem mean_dot (hf : ContDiff ℝ ∞ f) (p : P) (v : E m) :
    ⟪mean f (p,v),v⟫ = f (p,v) - f (p,0) := by
  rw [← Hadamard.quotient_eq hf]
  change InnerProductSpace.toDual ℝ (E m) (mean f (p,v)) v = _
  rw [mean,LinearIsometryEquiv.apply_symm_apply]

def transform (f : P × E m → ℝ) (p : P) (u : E (m+m)) :=
  shear (fun v => mean f (p,v)) (rotate (split m u))

def inverse (f : P × E m → ℝ) (p : P) (x : E m × E m) :=
  (split m).symm (unrotate (x.1,x.2 - mean f (p,x.1)))


omit [FiniteDimensional ℝ P] in
theorem left (f : P × E m → ℝ) (p : P) (u : E (m+m)) :
    inverse f p (transform f p u) = u := by
  simp only [inverse,transform,shear,add_sub_cancel_left,Prod.mk.eta,left_rotate,
    ContinuousLinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ P] in
theorem right (f : P × E m → ℝ) (p : P) (x : E m × E m) :
    transform f p (inverse f p x) = x := by
  simp only [inverse,transform,shear,ContinuousLinearEquiv.apply_symm_apply,right_rotate,
    add_sub_cancel,Prod.mk.eta]

theorem smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : P × E (m+m) => transform f x.1 x.2) := by
  have hm := mean_smooth hf
  unfold transform shear rotate
  fun_prop

theorem smooth_inv (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : P × E m × E m => inverse f x.1 x.2) := by
  have hm := mean_smooth hf
  unfold inverse unrotate
  fun_prop


theorem volume_transform (hf : ContDiff ℝ ∞ f) (p : P) :
    MeasurePreserving (transform f p) :=
  (volume_shear ((mean_smooth hf).continuous.comp
    ((continuous_const (y := p)).prodMk continuous_id))).comp ((volume_rotate m).comp (split_volume m))

def homeo (hf : ContDiff ℝ ∞ f) (p : P) : E (m+m) ≃ₜ E m × E m where
  toFun := transform f p
  invFun := inverse f p
  left_inv := left f p
  right_inv := right f p
  continuous_toFun := by
    have H := (smooth hf).continuous.comp ((continuous_const (y := p)).prodMk (continuous_id (X := E (m+m))))
    exact H
  continuous_invFun := by
    have H := (smooth_inv hf).continuous.comp ((continuous_const (y := p)).prodMk (continuous_id (X := E m × E m)))
    exact H

omit [FiniteDimensional ℝ P] in
theorem normal (hf : ContDiff ℝ ∞ f) (p : P) (u : E (m+m)) :
    let x := transform f p u
    2 * (f (p,x.1) - f (p,0) - ⟪x.2,x.1⟫) = form (signs m) u := by
  dsimp only [transform,shear]
  rw [inner_add_left,mean_dot hf,split_form,← identity_rotate]
  ring

end BerryTabor.Bilinear

