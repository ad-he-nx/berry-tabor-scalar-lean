module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-!
# Smooth division in several variables with parameters

A smooth function vanishing on the zero section is expressed as a
smooth family of linear maps applied to the fiber variable. Integration
along the straight segment preserves smoothness in the base parameters.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Hadamard

variable {E V F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def average (u : E × ℝ → F) (x : E) := ∫ t : ℝ in Ioc 0 1, u (x,t)

def baseDeriv (u : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ E ℝ)

variable {u : E × ℝ → F}

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem partial_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (baseDeriv u) :=
  (hu.fderiv_right (by simp)).clm_comp contDiff_const

omit [CompleteSpace F] in
theorem derivative (hu : ContDiff ℝ ∞ u) (x : E) :
    HasFDerivAt (average u) (average (baseDeriv u) x) x := by
  let G (x : E) (t : ℝ) := u (x,t)
  let H (x : E) (t : ℝ) := baseDeriv u (x,t)
  have hc (x) : Continuous (G x) := hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hh (x) : Continuous (H x) :=
    (partial_smooth hu).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn (partial_smooth hu).continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := H)
    (bound := fun _ => B) (μ := volume.restrict (Ioc (0:ℝ) 1))
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable) (hc x).integrableOn_Ioc
    (hh x).aestronglyMeasurable ?_ (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun y hy => hB (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  exact Eventually.of_forall fun t y _ => ((hu.differentiable (by simp)) (y,t)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))

omit [CompleteSpace F] in
theorem average_finite (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    ContDiff ℝ n (average u) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (average u) from fun x => (derivative hu x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (derivative hu x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (average u) = average (baseDeriv u) from funext fun x => (derivative hu x).fderiv]
    exact ih (partial_smooth hu)

omit [CompleteSpace F] in
theorem average_smooth (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (average u) :=
  contDiff_infty.mpr (average_finite hu)

def fiber (f : E × V → F) (p : (E × V) × ℝ) : V →L[ℝ] F :=
  (fderiv ℝ f (p.1.1,p.2 • p.1.2)).comp (ContinuousLinearMap.inr ℝ E V)

def quotient (f : E × V → F) := average (fiber f)

variable {f : E × V → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompleteSpace F] in
theorem fiber_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fiber f) :=
  ((hf.fderiv_right (by simp)).comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))).clm_comp contDiff_const

omit [CompleteSpace F] in
theorem quotient_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (quotient f) :=
  average_smooth (fiber_smooth hf)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem quotient_eq (hf : ContDiff ℝ ∞ f) (x : E) (v : V) :
    quotient f (x,v) v = f (x,v) - f (x,0) := by
  let F' := fun t : ℝ => fiber f ((x,v),t)
  have hc : Continuous F' := (fiber_smooth hf).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x,s • v)) (F' t v) t := by
    have hu : HasDerivAt (fun s : ℝ => (x,s • v)) (0,v) t :=
      HasDerivAt.prodMk (hasDerivAt_const t x) (by simpa using (hasDerivAt_id' t).smul_const v)
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hu
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hd t) ((hc.clm_apply continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul] at he
  rw [quotient,average,ContinuousLinearMap.integral_apply
    (show Integrable F' (volume.restrict (Ioc (0:ℝ) 1)) from hc.integrableOn_Ioc)]
  exact he

end BerryTabor.Hadamard
