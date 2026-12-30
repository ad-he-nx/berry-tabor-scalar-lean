module

public import BerryTabor.TestSpaceClosed
public import BerryTabor.ConcentrationFamily
public import BerryTabor.MorseIntegral

@[expose] public section


/-! # Continuity of smooth finite-dimensional families of test functions -/
noncomputable section
namespace BerryTabor.TestSpace
open Topology Filter Set ContDiffMapSupportedIn
open scoped Distributions ContDiff BoundedContinuousFunction
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : TopologicalSpace.Compacts E}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → 𝓓_{K}(E,F)}


def Smooth (a : V → 𝓓_{K}(E,F)) := ContDiff ℝ ∞ (fun w : V × E => a w.1 w.2)

namespace Smooth

theorem continuous (ha : Smooth a) : Continuous a := by
  have hf : Cube.Family (fun v => ⇑(a v)) :=
    (Cube.Family.constant (show ContDiff ℝ ∞ (fun w : V × E => a w.1 w.2) from ha)).comp
      ((Cube.Family.param continuous_id).prodMk (Cube.Family.constant contDiff_id))
  apply (continuous_iff_comp a).mpr
  intro i
  apply continuous_iff_continuousAt.mpr
  intro v
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hh : Continuous (fun p : V × E =>
      dist (iteratedFDeriv ℝ i (a v) p.2) (iteratedFDeriv ℝ i (a p.1) p.2)) :=
    ((hf.joint i).comp (continuous_const.prodMk continuous_snd)).dist (hf.joint i)
  have he : ∀ᶠ u in 𝓝 v, ∀ x ∈ (K : Set E),
      dist (iteratedFDeriv ℝ i (a v) x) (iteratedFDeriv ℝ i (a u) x) < ε := by
    refine K.isCompact.eventually_forall_of_forall_eventually (P := fun u x =>
      dist (iteratedFDeriv ℝ i (a v) x) (iteratedFDeriv ℝ i (a u) x) < ε) ?_
    intro x _
    exact (hh.tendsto (v,x)).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [he] with u hu x
  simp only [Function.comp_apply,structureMapCLM_top_apply]
  by_cases hx : x ∈ (K : Set E)
  · exact hu x hx
  rw [(a v).iteratedFDeriv_zero_on_compl hx,(a u).iteratedFDeriv_zero_on_compl hx,dist_self]
  exact hε

theorem comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (ha : Smooth a)
    {f : W → V} (hf : ContDiff ℝ ∞ f) : Smooth (fun w => a (f w)) :=
  (show ContDiff ℝ ∞ (fun w : V × E => a w.1 w.2) from ha).comp
    ((hf.comp contDiff_fst).prodMk contDiff_snd)

end Smooth
end BerryTabor.TestSpace
