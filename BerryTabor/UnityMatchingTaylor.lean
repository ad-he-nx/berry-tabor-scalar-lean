module

public import BerryTabor.UnitySymbolJet
public import BerryTabor.ScalarEuclidean

@[expose] public section


/-!
# Matching the Taylor coefficients of the observed left symbol

The derivatives are taken at fixed spatial and momentum coordinates.
Every coefficient has temperate growth by the joint symbol estimates.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}

namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}


structure Taylor (C : Coefficients P k N) (W : ChartWindow P)
    (f : X → ℝ) (a : ℝ → PhasePoint d → ℂ) : Prop where
  top : leading W f = a 0
  rest : ∀ i : Fin N, C.term W f i = fun w =>
    ((i.val+1).factorial : ℝ)⁻¹ • iteratedDeriv (i.val+1) (fun h => a h w) 0

namespace Taylor

variable (ht : C.Taylor W f a)
include ht

omit [BorelSpace M] in
theorem growth (hr : 0 < r) (hd : 0 < δ) (ha : JointBounds a δ r) : C.Growth W f where
  top := ht.top.symm ▸ ha.growth hr (left_mem_Icc.mpr hd.le)
  rest i := by
    rw [ht.rest]
    exact (HasTemperateGrowth.const ((i.val+1).factorial : ℝ)⁻¹).smul
      ((ha.parameters (i.val+1)).growth hr (left_mem_Icc.mpr hd.le))

omit [BorelSpace M] in
theorem eval (hd : 0 < δ) (ha : JointBounds a δ r) (h : ℝ) (w : PhasePoint d) :
    taylorWithinEval (fun t => a t w) N (Icc 0 δ) 0 h = C.polynomial W f (h,w) := by
  let g := fun t => a t w
  have he (j : ℕ) : iteratedDerivWithin j g (Icc 0 δ) 0 = iteratedDeriv j g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd)
      (((ha.smooth_h w).of_le (by simp)).contDiffAt) (left_mem_Icc.mpr hd.le)
  change taylorWithinEval g _ _ _ _ = _
  rw [taylor_within_apply,Finset.sum_range_succ',add_comm]
  simp only [he,sub_zero,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_mul,one_smul,
    iteratedDeriv_zero,polynomial,ht.top]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ht.rest,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  unfold g
  ring

end Taylor
end Coefficients
end BerryTabor.Canonical.Unity
