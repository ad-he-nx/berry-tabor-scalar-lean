module

public import BerryTabor.UnityPhysicalDifference

@[expose] public section


/-!
# Multiplication by the output cutoff preserves symbol estimates

Instead of commuting partial derivatives, use the product estimate on
first differences in momentum. The cutoff is independent of momentum.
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

variable {U K : Set (E d)} {χ : Plane.Cut (E d)}

namespace PhysicalClass


variable {C : ℕ → ℝ} {B : ℝ} {z : Left.Data d}

theorem diff_cut (a : ℝ → PhasePoint d → ℂ) (u v : E d) :
    diff (outputSymbol χ a) u v = fun t => factor χ t * diff a u v t := by
  funext t
  change (χ.val (t.2.1+0) : ℂ) * a _ _ - (χ.val (t.2.1+0) : ℂ) * a _ _ = _
  rw [add_zero]
  exact (mul_sub _ _ _).symm

theorem increment_cut (ha : PhysicalClass U a r) (ho : IsOpen U)
    (hχ : tsupport χ.val ⊆ U) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ positions U, est a r z C →
      ∀ u ∈ Metric.closedBall (0:E d) 1, ∀ v ∈ Metric.closedBall (0:E d) 1,
      ‖iteratedFDeriv ℝ n (uncurry (outputSymbol χ a)) (z+momentumInclusion d u) -
        iteratedFDeriv ℝ n (uncurry (outputSymbol χ a)) (z+momentumInclusion d v)‖ ≤
        B * symbolWeight (r-1) (coord d z.2.2) * ‖u-v‖ := by
  obtain ⟨L,hL,hl⟩ := shiftedWeight d (r-1)
  obtain ⟨D,hD,hd⟩ := product_bound χ C hC n
  refine ⟨D*L,mul_nonneg hD hL,fun z hz he u hu v hv => ?_⟩
  have he' (j) : ‖iteratedFDeriv ℝ j (diff a u v) z‖ ≤
      C j * (L * symbolWeight (r-1) (coord d z.2.2) * ‖u-v‖) := by
    rw [ha.diff_eq ho hz]
    exact (ha.increment ho hz he hC hl j hu hv).trans_eq (by ring)
  let A := uncurry (outputSymbol χ a)
  have hs := ha.smooth_output ho hχ
  have hh (w) : ContDiff ℝ ∞ (fun t => A (t + momentumInclusion d w)) :=
    hs.comp (contDiff_id.add contDiff_const)
  have ht : iteratedFDeriv ℝ n (diff (outputSymbol χ a) u v) z =
      iteratedFDeriv ℝ n A (z+momentumInclusion d u) -
      iteratedFDeriv ℝ n A (z+momentumInclusion d v) := by
    unfold A
    rw [diff,iteratedFDeriv_sub_apply (((hh u).of_le (by simp)).contDiffAt)
      (((hh v).of_le (by simp)).contDiffAt),iteratedFDeriv_comp_add_right,
      iteratedFDeriv_comp_add_right]
  change ‖iteratedFDeriv ℝ n A _ - iteratedFDeriv ℝ n A _‖ ≤ _
  rw [← ht,diff_cut]
  exact (hd U z _ _ ho hz ((ha.smooth_shift u).sub (ha.smooth_shift v)) he').trans_eq (by ring)

theorem mixed_cut (ha : PhysicalClass U a r) (ho : IsOpen U)
    (hχ : tsupport χ.val ⊆ U) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ positions U, est a r z C →
      ‖(fderiv ℝ (iteratedFDeriv ℝ n (uncurry (outputSymbol χ a))) z).comp
        (momentumInclusion d)‖ ≤ B * symbolWeight (r-1) (coord d z.2.2) := by
  obtain ⟨L,hL,hl⟩ := ha.increment_cut ho hχ C hC n
  refine ⟨L,hL,fun z hz he => ?_⟩
  let F := iteratedFDeriv ℝ n (uncurry (outputSymbol χ a))
  have hs := (ha.smooth_output ho hχ).differentiable_iteratedFDeriv
    (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  let G := fun u => F (z+momentumInclusion d u)
  have hd : HasFDerivAt G ((fderiv ℝ F z).comp (momentumInclusion d)) 0 := by
    have hh := (hs _).hasFDerivAt.comp (0:E d) ((momentumInclusion d).hasFDerivAt.const_add z)
    simp only [map_zero,add_zero] at hh
    exact hh
  let K : NNReal := ⟨L * symbolWeight (r-1) (coord d z.2.2),
    mul_nonneg hL (symbolWeight_pos _ _).le⟩
  change ‖(fderiv ℝ F z).comp (momentumInclusion d)‖ ≤ (K:ℝ)
  rw [← hd.fderiv]
  apply norm_fderiv_le_of_lipschitzOn ℝ (Metric.closedBall_mem_nhds (0:E d) one_pos)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hl z hz he u hu v hv

end PhysicalClass
end BerryTabor.Canonical.Unity
