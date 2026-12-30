module

public import BerryTabor.ConcentrationFamily
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section


/-! # Normal convergence on neighborhoods for families of all spatial derivatives -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology
open scoped ContDiff

variable {X Z I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Z]

structure Normal (f : I → Z → X → ℂ) : Prop where
  family : ∀ i, Cube.Family (f i)
  bound : ∀ n : ℕ, ∀ p : Z × X, ∃ B : I → ℝ, Summable B ∧
    ∀ᶠ q in 𝓝 p, ∀ i, ‖iteratedFDeriv ℝ n (f i q.1) q.2‖ ≤ B i

namespace Normal
variable {f : I → Z → X → ℂ} (h : Normal f)
include h

theorem summable (n : ℕ) (z : Z) (x : X) :
    Summable fun i => iteratedFDeriv ℝ n (f i z) x := by
  obtain ⟨B,hB,hb⟩ := h.bound n (z,x)
  exact .of_norm_bounded hB hb.self_of_nhds


theorem deriv (n : ℕ) (z : Z) (x : X) :
    HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ n (f i z) y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ n (f i z)) x) x := by
  obtain ⟨B,hB,hb⟩ := h.bound (n+1) (z,x)
  have he := (continuous_const.prodMk continuous_id :
      Continuous (fun y : X => (z,y))).continuousAt (x := x)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (he.eventually hb)
  refine hasFDerivAt_tsum_of_isPreconnected
    (f := fun i => iteratedFDeriv ℝ n (f i z))
    (f' := fun i => fderiv ℝ (iteratedFDeriv ℝ n (f i z)))
    hB Metric.isOpen_ball (convex_ball x r).isPreconnected ?_ ?_
    (Metric.mem_ball_self hr) (h.summable n z x) (Metric.mem_ball_self hr)
  · exact fun i y _ => (((h.family i).smooth z).differentiable_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) y).hasFDerivAt
  intro i y hy
  rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
  exact hr' hy i


theorem differentiate (n : ℕ) (z : Z) :
    iteratedFDeriv ℝ n (fun x => ∑' i, f i z x) =
      fun x => ∑' i, iteratedFDeriv ℝ n (f i z) x := by
  induction n with
  | zero =>
    ext1 x
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ X ℂ).symm.toContinuousLinearEquiv.map_tsum
  | succ n ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_left,ih]
    ext1 x
    rw [Function.comp_apply,(h.deriv n z x).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => X) ℂ).symm.toContinuousLinearEquiv.map_tsum

theorem joint (n : ℕ) :
    Continuous (fun q : Z × X => iteratedFDeriv ℝ n (fun x => ∑' i, f i q.1 x) q.2) := by
  simp_rw [h.differentiate]
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨B,hB,hb⟩ := h.bound n p
  exact tendsto_tsum_of_dominated_convergence hB
    (fun i => ((h.family i).joint n).continuousAt) hb

theorem tsum : Cube.Family fun z x => ∑' i, f i z x := by
  refine ⟨fun z => contDiff_iff_continuous_differentiable.mpr ⟨fun n _ =>
    (h.joint n).comp (continuous_const.prodMk continuous_id),?_⟩,h.joint⟩
  intro n _ x
  rw [h.differentiate]
  exact (h.deriv n z x).differentiableAt

end Normal
end BerryTabor.Toroidal.RapidModes
