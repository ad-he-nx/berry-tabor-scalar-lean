module

public import BerryTabor.TestSpaceFamily
public import BerryTabor.StationaryFamilyFlow

@[expose] public section


/-! # Exact first differences of test functions with fixed compact support -/
noncomputable section
namespace BerryTabor.TestSpace
open Topology Filter Set ContDiffMapSupportedIn
open scoped Distributions ContDiff BoundedContinuousFunction
variable {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : TopologicalSpace.Compacts E}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → 𝓓_{K}(E,F)}

namespace Smooth
open MeasureTheory
variable (ha : Smooth a)

def shift (a : V → 𝓓_{K}(E,F)) (p : V) (r : E × V) := a (p+r.2) r.1

theorem shift_smooth (ha : Smooth a) (p : V) : ContDiff ℝ ∞ (shift a p) :=
  (show ContDiff ℝ ∞ (fun w : V × E => a w.1 w.2) from ha).comp
    ((contDiff_const.add contDiff_snd).prodMk contDiff_fst)

theorem inactive (p : V) {x : E} (hx : x ∉ (K : Set E)) (v : V) :
    fderiv ℝ (shift a p) (x,v) = 0 := by
  have he : shift a p =ᶠ[𝓝 (x,v)] 0 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (K.isCompact.isClosed.isOpen_compl.mem_nhds hx)] with y hy
    exact (a _).zero_on_compl hy
  rw [he.fderiv_eq]
  simp

variable [CompleteSpace F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

def diff (ha : Smooth a) (p v r : V) : 𝓓_{K}(E,F) where
  toFun x := Hadamard.quotient (shift a p) (x,r-p) v
  contDiff' := ((Hadamard.quotient_smooth (ha.shift_smooth p)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  zero_on_compl' x hx := by
    simp [Hadamard.quotient,Hadamard.average,Hadamard.fiber,inactive (a := a) p hx]

theorem diff_smooth (p v : V) : Smooth (ha.diff p v) :=
  ((Hadamard.quotient_smooth (ha.shift_smooth p)).comp
    (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const))).clm_apply contDiff_const

theorem diff_self (p v : V) (x : E) :
    ha.diff p v p x = fderiv ℝ (fun w : V × E => a w.1 w.2) (p,x) (v,0) := by
  change Hadamard.quotient (shift a p) (x,p-p) v = _
  rw [sub_self]
  simp only [Hadamard.quotient,Hadamard.average,Hadamard.fiber,smul_zero,
    setIntegral_const,Measure.real,Real.volume_Ioc]
  simp only [sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
  let L : E × V → V × E := fun y => (p+y.2,y.1)
  have hc : ContDiff ℝ ∞ (fun w : V × E => a w.1 w.2) := ha
  have he := ((hc.differentiable (by simp)) (L (x,0))).hasFDerivAt.comp (x,0)
    ((hasFDerivAt_snd.const_add p).prodMk hasFDerivAt_fst)
  rw [show fderiv ℝ (shift a p) (x,0) = _ from he.fderiv]
  simp [L]

theorem variation (v : V) : Smooth (fun p => ha.diff p v p) := by
  have hc : ContDiff ℝ ∞ (fun w : V × E => a w.1 w.2) := ha
  unfold Smooth
  simp_rw [ha.diff_self]
  exact (hc.fderiv_right (by simp)).clm_apply contDiff_const

open Stationary.Family
theorem difference {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V) (r p : V) :
    a r - a p = ∑ i, coordinate b i (r-p) • ha.diff p (b i) r := by
  apply DFunLike.ext
  intro x
  simp only [FunLike.coe_sub,Pi.sub_apply,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,
    Pi.smul_apply]
  let L : V →L[ℝ] F := Hadamard.quotient (shift a p) (x,r-p)
  have he : L (r-p) = a r x - a p x := by
    unfold L
    rw [Hadamard.quotient_eq (ha.shift_smooth p)]
    simp [shift]
  change a r x - a p x = ∑ i, b.repr (r-p) i • L (b i)
  rw [← he]
  conv_lhs => rw [← b.sum_repr (r-p)]
  simp only [map_sum,map_smul]

end Smooth
end BerryTabor.TestSpace
