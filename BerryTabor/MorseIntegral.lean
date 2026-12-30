module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


/-! # Smoothness of compact parameter integrals -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


open Metric MeasureTheory

variable [FiniteDimensional ℝ V]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def average (f : V × ℝ → F) (x : V) := ∫ t in Icc (0:ℝ) 1, f (x,t)

def dx (f : V × ℝ → F) (p : V × ℝ) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ V ℝ)

variable {f : V × ℝ → F}

omit [FiniteDimensional ℝ V] [CompleteSpace F] in
theorem smooth_dx (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

omit [CompleteSpace F] in
theorem average_deriv (hf : ContDiff ℝ ∞ f) (x : V) :
    HasFDerivAt (average f) (average (dx f) x) x := by
  let S := Icc (0:ℝ) 1
  have hc : IsCompact (closedBall x 1 ×ˢ S) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hd := (smooth_dx hf).continuous
  obtain ⟨B,hB⟩ := hc.bddAbove_image hd.norm.continuousOn
  have ht (x : V) : Continuous (fun t => f (x,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict S) (F := fun x t => f (x,t)) (F' := fun x t => dx f (x,t))
    (bound := fun _ => B) (closedBall_mem_nhds x one_pos)
    (.of_forall fun y => (ht y).aestronglyMeasurable)
    ((ht x).continuousOn.integrableOn_compact isCompact_Icc)
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))]
      with t ht
    intro y hy
    exact hB (mem_image_of_mem _ (show (y,t) ∈ closedBall x 1 ×ˢ S from ⟨hy,ht⟩))
  · filter_upwards with t
    intro y _
    have hi : HasFDerivAt (fun z : V => (z,t)) (ContinuousLinearMap.inl ℝ V ℝ) y :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact ((hf.differentiable (by simp) _).hasFDerivAt).comp y hi

theorem smooth_average (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (average f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    have hd : Differentiable ℝ (average f) := fun x => (average_deriv hf x).differentiableAt
    simpa using hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (smooth_dx hf),average_deriv hf⟩

end BerryTabor.Morse
