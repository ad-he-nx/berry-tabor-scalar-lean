module

public import BerryTabor.UnitySymbolLinear

@[expose] public section


/-! # The uniform first-order error follows from parameter differentiation -/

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

namespace JointBounds

variable (ha : JointBounds a δ r)


include ha

theorem variation (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Icc 0 δ, ∀ ξ y,
      ‖iteratedFDeriv ℝ n (coordinates a h ξ - coordinates a 0 ξ) y‖ ≤
        h * (B * symbolWeight r ξ) := by
  obtain ⟨C,hC,hc⟩ := ha.estimate (n+1)
  let L := ContinuousLinearMap.inl ℝ ℝ (PhasePoint d)
  let A := restrictLinear d n
  let g := iteratedFDeriv ℝ n (uncurry a)
  have hg : Differentiable ℝ g := ha.smooth.differentiable_iteratedFDeriv
    (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  refine ⟨‖A‖ * C * ‖L‖,by positivity,fun h hh ξ y => ?_⟩
  let u := fun t => iteratedFDeriv ℝ n (coordinates a t ξ) y
  have he (t) : HasFDerivAt u (A.comp ((fderiv ℝ g (atCoord t ξ y)).comp L)) t := by
    have hu : HasFDerivAt (fun s => atCoord s ξ y) L t :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    unfold u
    simp_rw [ha.spatial_eq]
    exact A.hasFDerivAt.comp t ((hg _).hasFDerivAt.comp t hu)
  have hb (t) (ht : t ∈ Icc 0 δ) :
      ‖fderiv ℝ u t‖ ≤ ‖A‖ * C * ‖L‖ * symbolWeight r ξ := by
    rw [(he t).fderiv]
    have hu := hc _ ht (atCoord t ξ y).2
    rw [weight,← norm_fderiv_iteratedFDeriv] at hu
    let T := fderiv ℝ g (atCoord t ξ y)
    apply (A.opNorm_comp_le (T.comp L)).trans
    exact (mul_le_mul_of_nonneg_left ((T.opNorm_comp_le L).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)
  have hs := (convex_Icc 0 δ).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (he t).differentiableAt) hb (left_mem_Icc.mpr (hh.1.trans hh.2)) hh
  rw [sub_zero,Real.norm_of_nonneg hh.1,mul_comm _ h] at hs
  rw [iteratedFDeriv_sub_apply (((ha.smooth_coord h ξ).of_le (by simp)).contDiffAt)
    (((ha.smooth_coord 0 ξ).of_le (by simp)).contDiffAt)]
  exact hs

end JointBounds
end BerryTabor.Canonical.Unity
