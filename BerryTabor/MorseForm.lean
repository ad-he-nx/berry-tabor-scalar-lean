module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
set_option synthInstance.maxHeartbeats 80000


/-! # Local congruence of nondegenerate quadratic forms

The map solved by the inverse function theorem has identity derivative on
the full space of bilinear forms. No choice of differentiably varying
eigenvectors, nor of positive signature, is needed.
-/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


abbrev Bil (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

abbrev Hess (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V ≃L[ℝ] (V →L[ℝ] ℝ)

def flip : Bil V →L[ℝ] Bil V :=
  (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toLinearIsometry.toContinuousLinearMap

variable (H : Hess V)

def displace (A : Bil V) := H.symm.toContinuousLinearMap.comp A

def equation (A : Bil V) : Bil V :=
  A + (1/4:ℝ) • (flip A).comp (displace H A)

theorem equation_zero : equation H 0 = 0 := by
  ext x y
  simp [equation]

theorem equation_smooth : ContDiff ℝ ∞ (equation H) := by
  unfold equation displace
  fun_prop

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem equation_deriv :
    HasFDerivAt (equation H) (ContinuousLinearEquiv.refl ℝ (Bil V) : Bil V →L[ℝ] Bil V) 0 := by
  have hd : Differentiable ℝ (displace H) := by
    exact (show ContDiff ℝ ∞ (displace H) from by unfold displace; fun_prop).differentiable (by simp)
  have hf : Differentiable ℝ (flip (V := V)) := (show ContDiff ℝ ∞ (flip (V := V)) from by fun_prop).differentiable (by simp)
  have ha := (hf 0).hasFDerivAt
  have hu := HasFDerivAt.clm_comp (𝕜 := ℝ) (E := Bil V) (F := V) (G := V) (H := V →L[ℝ] ℝ)
    (x := 0) (c := flip) (d := displace H) ha (hd 0).hasFDerivAt
  have hw := hu.const_smul (1/4:ℝ)
  have he := (hasFDerivAt_id (𝕜 := ℝ) (0 : Bil V)).add hw
  convert! he using 1
  ext A x y
  simp [displace]


def move (A : Bil V) (x : V) := x + (1/2:ℝ) • displace H A x

theorem congruence (hs : ∀ x y, H x y = H y x) (A : Bil V) (x : V) :
    H (move H A x) (move H A x) = H x x + equation H A x x := by
  let y := displace H A x
  have he : H y = A x := H.apply_symm_apply _
  have hx : H x y = A x x := by rw [hs,he]
  change H (x + (1/2:ℝ) • y) (x + (1/2:ℝ) • y) = H x x + (A x x + (1/4:ℝ) * A x y)
  simp only [map_add,map_smul,add_apply,smul_apply,he,hx,smul_eq_mul]
  ring

end BerryTabor.Morse
