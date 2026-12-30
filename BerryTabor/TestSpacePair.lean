module

public import BerryTabor.TestSpaceWeak

@[expose] public section


/-!
# Smoothness of the pairing with a moving test function

We use a coordinate expansion of the first difference of a test function.
The weak derivative of the distribution is again continuous on tests.
-/
noncomputable section
namespace BerryTabor.TestSpace
open Topology Filter Set ContDiffMapSupportedIn
open scoped Distributions ContDiff BoundedContinuousFunction
variable {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : TopologicalSpace.Compacts E}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → 𝓓_{K}(E,F)}

variable [CompleteSpace F]
variable {T : V → Dual K F} [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

namespace Weak
open Stationary.Family

variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V)

theorem pairing_derivative (hT : Weak T) (ha : Smooth a) (p : V) :
    HasFDerivAt (fun x => T x (a x))
      ((∑ i, (coordinate b i).smulRight (T p (ha.diff p (b i) p))) +
        ∑ i, (coordinate b i).smulRight (fderiv ℝ (fun y => T y (a p)) p (b i))) p := by
  let g (x : V) := T x (a p)
  let r (x : V) := T x (a x) - g x
  let A (x : V) := ∑ i, (coordinate b i).smulRight (T x (ha.diff p (b i) x))
  have hc : Continuous A :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V ℂ (coordinate b i)).continuous.comp
        (hT.evaluate (ha.diff_smooth p (b i)).continuous)
  have hr : HasFDerivAt r (A p) p := by
    refine Stationary.slope hc ?_
    intro x
    rw [show r p = 0 from sub_self _,sub_zero]
    change T x (a x) - T x (a p) = A x (x-p)
    rw [← map_sub,ha.difference b]
    simp only [map_sum,map_smul,A,sum_apply,ContinuousLinearMap.smulRight_apply]
  have hg := ((hT (a p)).differentiable (by simp) p).hasFDerivAt
  have he : fderiv ℝ g p = ∑ i, (coordinate b i).smulRight (fderiv ℝ g p (b i)) := by
    ext x
    rw [sum_apply]
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,ContinuousLinearMap.smulRight_apply]
    rfl
  change HasFDerivAt _ (A p + ∑ i, (coordinate b i).smulRight (fderiv ℝ g p (b i))) p
  rw [← he]
  exact (hr.add hg).congr_of_eventuallyEq
    (.of_forall fun x => (sub_add_cancel _ (g x)).symm)

theorem smooth_eval (hT : Weak T) (ha : Smooth a) : ContDiff ℝ ∞ (fun x => T x (a x)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing a T with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact hT.evaluate ha.continuous
  | succ n ih =>
    let e := Module.finBasis ℝ V
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (pairing_derivative e hT ha p).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun x => T x (a x)) = _ from
      funext (fun p => (pairing_derivative e hT ha p).fderiv)]
    refine (ContDiff.sum (fun i _ => contDiff_const.smulRight (ih hT (ha.variation (e i))))).add ?_
    refine ContDiff.sum (fun i _ => contDiff_const.smulRight ?_)
    obtain ⟨L,hL,he⟩ := hT.derivative (e i)
    simp_rw [← he]
    exact ih hL ha

end Weak
end BerryTabor.TestSpace
