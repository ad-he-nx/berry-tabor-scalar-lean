module

public import BerryTabor.TestSpaceSlopes
public import Mathlib.Topology.MetricSpace.Equicontinuity

@[expose] public section


/-! # Weakly smooth families of distributions

Banach–Steinhaus supplies continuity both of pointwise limits and of
evaluation along continuous families of tests.
-/
noncomputable section
namespace BerryTabor.TestSpace
open Topology Filter Set ContDiffMapSupportedIn
open scoped Distributions ContDiff BoundedContinuousFunction
variable {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : TopologicalSpace.Compacts E}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → 𝓓_{K}(E,F)}

abbrev Dual (K : TopologicalSpace.Compacts E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓓_{K}(E,F) →L[ℝ] ℂ

def Weak (T : V → Dual K F) : Prop := ∀ b, ContDiff ℝ ∞ (fun v => T v b)

variable [CompleteSpace F]
variable {T : V → Dual K F}

theorem pointwise {I : Type} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
    {T : I → Dual K F} {f : 𝓓_{K}(E,F) → ℂ}
    (h : ∀ b, Tendsto (fun i => T i b) l (𝓝 (f b))) :
    ∃ L : Dual K F, ∀ b, L b = f b := by
  have := baire (K := K) (F := F)
  exact ⟨continuousLinearMapOfTendsto T (tendsto_pi_nhds.mpr h),fun _ => rfl⟩

namespace Weak
theorem evaluate (hT : Weak T) (ha : Continuous a) : Continuous (fun x => T x (a x)) := by
  have := baire (K := K) (F := F)
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  let L : ℕ → Dual K F := fun n => T (u n)
  have he (b) : Tendsto (fun n => L n b) atTop (𝓝 (T x b)) :=
    ((hT b).continuous.tendsto x).comp hu
  have heq : Equicontinuous (fun n => ⇑(L n)) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := L)
      (fun b => (he b).isVonNBounded_range ℝ)).equicontinuous
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf := (Metric.equicontinuousAt_iff_right.mp (heq (a x))) _ (half_pos hε)
  filter_upwards [((ha.tendsto x).comp hu).eventually hf,
    (Metric.tendsto_nhds.mp (he (a x))) _ (half_pos hε)] with n hn hm
  exact (dist_triangle _ (L n (a x)) _).trans_lt
    (add_halves ε ▸ add_lt_add (by rw [dist_comm]; exact hn n) hm)

theorem derivative (hT : Weak T) (v : V) :
    ∃ L : V → Dual K F, Weak L ∧ ∀ x b, L x b = fderiv ℝ (fun y => T y b) x v := by
  have h (x : V) : ∃ L : Dual K F, ∀ b, L b = fderiv ℝ (fun y => T y b) x v := by
    refine pointwise (l := 𝓝[≠] (0:ℝ)) (T := fun t => t⁻¹ • (T (x+t • v) - T x)) ?_
    intro b
    exact (((hT b).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  choose L hL using h
  refine ⟨L,?_,hL⟩
  intro b
  simp_rw [hL]
  exact ((hT b).fderiv_right (by simp)).clm_apply contDiff_const

end Weak
end BerryTabor.TestSpace
