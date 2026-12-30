module

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import BerryTabor.RareProbePair

@[expose] public section


/-!
# Scalar coefficient branch for a smooth remainder

The Jacobian in the constant coefficient is computed by differentiating
the full real parameter map along the corresponding coordinate line.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Probe
open Rare

variable {d : ℕ}

def line (v : CoeffVector d) (u : ℝ) : Parameters d :=
  Function.update (vec v) (constantAxis d) u

def unitDir (d : ℕ) : Parameters d := fun i => if i = constantAxis d then 1 else 0

lemma unitDir_bound (d : ℕ) : ‖unitDir d‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  unfold unitDir
  split <;> simp

lemma line_continuous : Continuous (fun p : CoeffVector d × ℝ => line p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = constantAxis d
  · subst i
    simpa [line] using (continuous_snd : Continuous (Prod.snd : CoeffVector d × ℝ → ℝ))
  · simp only [line, Function.update_of_ne hi]
    exact (continuous_apply i).comp (vec_continuous.comp continuous_fst)

lemma line_derivative (v : CoeffVector d) (u : ℝ) : HasDerivAt (line v) (unitDir d) u := by
  refine hasDerivAt_pi.mpr fun i => ?_
  by_cases hi : i = constantAxis d
  · subst i
    simpa [line,unitDir] using hasDerivAt_id' u
  · simpa [line,unitDir,hi] using hasDerivAt_const (x := u) (vec v i)

lemma line_dist (v : CoeffVector d) (u t : ℝ) : ‖line v u - line v t‖ ≤ |u-t| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  by_cases hi : i = constantAxis d
  · subst i
    simp [line,Real.norm_eq_abs]
  · simp [line,hi,abs_nonneg]

lemma line_on (v : CoeffVector d) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    line v u = vec (insertConstant (v,u)) := by
  ext i
  by_cases hi : i = constantAxis d
  · subst i
    simp [line,vec,insertConstant_value _ hu]
  · simp [line,vec,hi,insertConstant_else _ _ _ hi]

lemma line_in (v : CoeffVector d) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    line v u ∈ Icc (fun _ => -1) (fun _ => 1) := by
  rw [line_on v hu]
  exact vec_box _

/-- Smoothness and a common bound for the first two parameter derivatives. -/
structure ParameterBounds (R : Parameters d → ℝ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  smooth : ContDiff ℝ 2 R
  first : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), ‖fderiv ℝ R w‖ ≤ D
  second : ∀ w ∈ Icc (fun _ => -1) (fun _ => 1), ‖fderiv ℝ (fderiv ℝ R) w‖ ≤ D

namespace ParameterBounds

variable {R : Parameters d → ℝ} {D : ℝ} (P : ParameterBounds R D)

include P in
lemma jacobian_bound (v : CoeffVector d) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    |fderiv ℝ R (line v u) (unitDir d)| ≤ D := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ R _).le_of_opNorm_le (P.first _ (line_in v hu)) _).trans
    (mul_le_of_le_one_right P.nonneg (unitDir_bound _))

include P in
lemma jacobian_lip (v : CoeffVector d) {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |fderiv ℝ R (line v u) (unitDir d) - fderiv ℝ R (line v t) (unitDir d)| ≤ D * |u-t| := by
  have hc : ContDiff ℝ 1 (fderiv ℝ R) := P.smooth.fderiv_right (by norm_num)
  have he := (convex_Icc (fun _ => -1) (fun _ => 1)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hc.differentiable (by simp) z) P.second (line_in v ht) (line_in v hu)
  have hb := he.trans (mul_le_mul_of_nonneg_left (line_dist v u t) P.nonneg)
  rw [← Real.norm_eq_abs, ← sub_apply]
  exact ((fderiv ℝ R _ - fderiv ℝ R _).le_of_opNorm_le hb _).trans
    (mul_le_of_le_one_right (mul_nonneg P.nonneg (abs_nonneg _)) (unitDir_bound _))

end ParameterBounds

namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Chart d E) (q : Cell d) {h A A₀ D : ℝ} (H : E → ℝ)
    (R : E → Parameters d → ℝ) (x : E)

lemma slopes_continuous : Continuous (fun v => C.slopes q v x) := by
  unfold slopes
  fun_prop

def branchData (hA : A₀ ≤ A) (P : ParameterBounds (R x) D) (v : CoeffVector d) :
    ScalarAffine h A₀ D where
  c := H x + A * C.slopes q v x
  B := A
  R u := R x (line v u)
  J u := fderiv ℝ (R x) (line v u) (unitDir d)
  lower := hA
  derivative u _ :=
    (P.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (line_derivative v u)
  bounded _ hu := P.jacobian_bound v hu
  lip _ hu _ ht := P.jacobian_lip v hu ht

def levelSite (hA : A₀ ≤ A) (hA₀ : 0 < A₀) (hh : 0 ≤ h) (hs : h*D ≤ A₀/2)
    (P : ParameterBounds (R x) D) :
    Site (vectorLaw d) weight (vectorLaw d) (C.level q h A H R x) (A₀/2) 1 := by
  refine affineSite hA₀ hh hs (C.branchData q H R x hA P)
    (measurable_const.add (measurable_const.mul (C.slopes_continuous q x).measurable))
    measurable_const (P.smooth.continuous.comp line_continuous).measurable
    (((P.smooth.continuous_fderiv (by simp)).comp line_continuous).clm_apply
      continuous_const).measurable ?_
  intro v u hu
  simp only [branchData,level,C.affine_constant q v x hu,line_on v hu]
  ring

end Chart
end BerryTabor.Probe
