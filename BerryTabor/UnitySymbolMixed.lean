module

public import BerryTabor.UnitySymbolLinear

@[expose] public section


/-! # A single momentum derivative reduces the symbol order -/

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


def MomentumBound (a : ℝ → PhasePoint d → ℂ) (δ r : ℝ) (n : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 δ, ∀ w : PhasePoint d,
    ‖(fderiv ℝ (iteratedFDeriv ℝ n (uncurry a)) (h,w)).comp (momentumInclusion d)‖ ≤
      C * symbolWeight (r-1) (coord d w.2)

theorem d_coord (h : ℝ) (ξ y : Rare.Box.Point d) :
    HasFDerivAt (fun η => atCoord h η y)
      ((momentumInclusion d).comp (coord d).symm.toContinuousLinearMap) ξ := by
  have he := (hasFDerivAt_const (𝕜 := ℝ) h ξ).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) ((coord d).symm y) ξ).prodMk
      (coord d).symm.toContinuousLinearMap.hasFDerivAt)
  exact he

include ha

theorem mixed (n : ℕ) (hM : MomentumBound a δ r n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Icc 0 δ, ∀ y,
      Differentiable ℝ (fun ξ => iteratedFDeriv ℝ n (coordinates a h ξ) y) ∧
        ∀ ξ, ‖fderiv ℝ (fun η => iteratedFDeriv ℝ n (coordinates a h η) y) ξ‖ ≤
          B * symbolWeight (r-1) ξ := by
  obtain ⟨C,hC,hc⟩ := hM
  let L := (coord d).symm.toContinuousLinearMap
  let A := restrictLinear d n
  let g := iteratedFDeriv ℝ n (uncurry a)
  have hg : Differentiable ℝ g := ha.smooth.differentiable_iteratedFDeriv
    (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  refine ⟨‖A‖ * C * ‖L‖,by positivity,fun h hh y => ?_⟩
  have he (ξ) : HasFDerivAt (fun η => iteratedFDeriv ℝ n (coordinates a h η) y)
      (A.comp (((fderiv ℝ g (atCoord h ξ y)).comp (momentumInclusion d)).comp L)) ξ := by
    simp_rw [ha.spatial_eq]
    exact A.hasFDerivAt.comp ξ ((hg _).hasFDerivAt.comp ξ (d_coord h ξ y))
  refine ⟨fun ξ => (he ξ).differentiableAt,fun ξ => ?_⟩
  rw [(he ξ).fderiv]
  have hu := hc _ hh (atCoord h ξ y).2
  rw [weight] at hu
  let T := (fderiv ℝ g (atCoord h ξ y)).comp (momentumInclusion d)
  apply (A.opNorm_comp_le (T.comp L)).trans
  exact (mul_le_mul_of_nonneg_left ((T.opNorm_comp_le L).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)

end JointBounds
end BerryTabor.Canonical.Unity
