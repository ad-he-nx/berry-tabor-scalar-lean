module

public import BerryTabor.ConcentrationHarmonicBase

@[expose] public section


/-!
# Rapid decay by finite differences

One angular difference by a half wavelength doubles a Fourier
coefficient in norm. The mean-value bound costs one derivative of
the smooth periodic lift. Iterating works unchanged for multilinear
forms occurring as action derivatives.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedSpace ℝ Y]

def avg (f : Angle d → Y) (k : lattice d) := ∫ t, mFourier (-label k) t • f t

def diff (f : Angle d → Y) (v : Point d) (t : Angle d) := f t - f (t + project v)

theorem unit_norm (n : Label d) (t : Angle d) : ‖mFourier n t‖ = 1 := by
  simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

theorem avg_norm {f : Angle d → Y} {C : ℝ} (hf : ∀ y, ‖f (project y)‖ ≤ C)
    (k : lattice d) : ‖avg f k‖ ≤ C := by
  have he : ∀ t : Angle d, ‖mFourier (-label k) t • f t‖ ≤ C := by
    intro t
    obtain ⟨y,rfl⟩ := project_surjective d t
    rw [norm_smul,unit_norm,one_mul]
    exact hf y
  simpa only [avg,Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := volume) (Eventually.of_forall he)

theorem avg_diff {f : Angle d → Y} (hf : Continuous f) {v : Point d} {k : lattice d}
    (hv : ∀ t : Angle d, mFourier (-label k) (t + project v) = -mFourier (-label k) t) :
    ‖avg f k‖ ≤ ‖avg (diff f v) k‖ := by
  let g (t : Angle d) := mFourier (-label k) t • f t
  have hg : Continuous g := (mFourier _).continuous.smul hf
  have he : avg (diff f v) k = avg f k + avg f k := by
    change (∫ t, mFourier (-label k) t • diff f v t) = (∫ t, g t) + ∫ t, g t
    have hi : Integrable g volume := hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun t => g (t+project v)) volume :=
      (hg.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    conv_rhs => rhs; rw [← integral_add_right_eq_self (μ := volume) g (project v)]
    rw [← integral_add hi hj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [diff,g,hv,smul_add,smul_neg,neg_smul,sub_eq_add_neg]
  rw [he,← two_smul ℝ,norm_smul]
  norm_num
  linarith [norm_nonneg (avg f k)]

omit [NormedSpace ℂ Y] in
theorem difference_bound {g : Point d → Y} (hg : ContDiff ℝ ∞ g)
    {n : ℕ} {C : ℝ} (hb : ∀ x, ‖iteratedFDeriv ℝ (n+1) g x‖ ≤ C) (v x : Point d) :
    ‖iteratedFDeriv ℝ n (g - fun t => g (t+v)) x‖ ≤ C * ‖v‖ := by
  have hh : ContDiff ℝ ∞ (fun t => g (t+v)) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [iteratedFDeriv_sub_apply (hg.of_le (by simp)).contDiffAt (hh.of_le (by simp)).contDiffAt,
    iteratedFDeriv_comp_add_right,norm_sub_rev]
  have he (y) : ‖fderiv ℝ (iteratedFDeriv ℝ n g) y‖ ≤ C := by
    rw [fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact hb y
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n g) := hg.differentiable_iteratedFDeriv
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  simpa only [add_sub_cancel_left] using (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) (fun y _ => he y) (mem_univ x) (mem_univ (x+v))

theorem avg_weighted {f : Angle d → Y} (hf : Continuous f)
    (hs : ContDiff ℝ ∞ (f ∘ project)) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖iteratedFDeriv ℝ n (f ∘ project) x‖ ≤ C) (k : lattice d) :
    ‖avg f k‖ * ‖k‖^n ≤ C * (factor d)^n := by
  induction n generalizing f C with
  | zero =>
    simp only [pow_zero,mul_one]
    exact avg_norm (fun y => by simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using hb y) k
  | succ n ih =>
    have hp : 0 ≤ factor d := norm_nonneg _
    by_cases hk : k = 0
    · rw [hk,norm_zero,zero_pow (by omega),mul_zero]
      positivity
    obtain ⟨v,hv,he⟩ := half_period hk
    have hu : Continuous (diff f v) := hf.sub (hf.comp (continuous_id.add continuous_const))
    have hg : diff f v ∘ project = (f ∘ project) - fun t => (f ∘ project) (t+v) := by
      funext y
      simp only [Function.comp_apply,diff,project_add,Pi.sub_apply]
    have hs' : ContDiff ℝ ∞ (diff f v ∘ project) := by
      rw [hg]
      exact hs.sub (hs.comp (contDiff_id.add contDiff_const))
    have hb' (x) : ‖iteratedFDeriv ℝ n (diff f v ∘ project) x‖ ≤ C * ‖v‖ := by
      rw [hg]
      exact difference_bound hs hb v x
    have hh := ih hu hs' (mul_nonneg hC (norm_nonneg _)) hb'
    calc
      _ ≤ ‖avg (diff f v) k‖ * ‖k‖^n * ‖k‖ := by
        rw [pow_succ,← mul_assoc]
        gcongr
        exact avg_diff hf he
      _ ≤ (C * ‖v‖ * (factor d)^n) * ‖k‖ := by gcongr
      _ = C * (factor d)^n * (‖v‖ * ‖k‖) := by ring
      _ ≤ C * (factor d)^n * factor d := by gcongr
      _ = _ := by ring

theorem avg_decay {f : Angle d → Y} (hf : Continuous f)
    (hs : ContDiff ℝ ∞ (f ∘ project)) {n : ℕ} {C D : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖iteratedFDeriv ℝ n (f ∘ project) x‖ ≤ C)
    (hd : ∀ x, ‖f (project x)‖ ≤ D) (k : lattice d) :
    ‖avg f k‖ * (1+‖k‖)^n ≤ max D (C * factor d ^ n) * 2^n := by
  rcases le_total ‖k‖ 1 with hm | hm
  · exact mul_le_mul ((avg_norm hd k).trans (le_max_left _ _))
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      ((norm_nonneg _).trans ((avg_norm hd k).trans (le_max_left _ _)))
  calc
    _ ≤ ‖avg f k‖ * (‖k‖ * 2)^n := by gcongr; linarith
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((avg_weighted hf hs hC hb k).trans (le_max_right _ _)) (by positivity)

end BerryTabor.Toroidal.Angular
