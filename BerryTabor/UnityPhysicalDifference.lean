module

public import BerryTabor.UnityPhysicalClass

@[expose] public section


/-! # Weighted first differences of the raw symbol and its joint derivatives -/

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


theorem shiftedWeight (d : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ u : E d, ‖u‖ ≤ 1 →
      symbolWeight s (coord d (ξ+u)) ≤ B * symbolWeight s (coord d ξ) := by
  obtain ⟨k,C,hC,hc⟩ := symbolWeight_growth d s
  let L := (coord d).toContinuousLinearMap
  refine ⟨C*(1+‖L‖)^k,by positivity,fun ξ u hu => ?_⟩
  have hs : ‖coord d u‖ ≤ ‖L‖ := (L.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  rw [map_add,mul_right_comm]
  exact (hc _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hs _) _) (mul_nonneg hC.le (symbolWeight_pos s _).le))

def est (a : ℝ → PhasePoint d → ℂ) (r : ℝ) (z : Left.Data d) (C : ℕ → ℝ) :=
  ∀ j : ℕ, ∀ ξ : E d,
    ‖iteratedFDeriv ℝ j (uncurry a) (z.1,z.2.1,ξ)‖ ≤ C j * symbolWeight r (coord d ξ) ∧
    ‖(fderiv ℝ (iteratedFDeriv ℝ j (uncurry a)) (z.1,z.2.1,ξ)).comp (momentumInclusion d)‖ ≤
      C j * symbolWeight (r-1) (coord d ξ)

variable {C : ℕ → ℝ} {B : ℝ} {z : Left.Data d}

theorem increment (ha : PhysicalClass U a r) (ho : IsOpen U) (hz : z ∈ positions U)
    (he : est a r z C) (hC : ∀ i, 0 ≤ C i)
    (hb : ∀ ξ u : E d, ‖u‖ ≤ 1 →
      symbolWeight (r-1) (coord d (ξ+u)) ≤ B * symbolWeight (r-1) (coord d ξ))
    (n : ℕ) {u v : E d} (hu : u ∈ Metric.closedBall (0:E d) 1)
    (hv : v ∈ Metric.closedBall (0:E d) 1) :
    ‖iteratedFDeriv ℝ n (uncurry a) (z+momentumInclusion d u) -
      iteratedFDeriv ℝ n (uncurry a) (z+momentumInclusion d v)‖ ≤
      C n * B * symbolWeight (r-1) (coord d z.2.2) * ‖u-v‖ := by
  let g := iteratedFDeriv ℝ n (uncurry a)
  let L := momentumInclusion d
  let F (u) := g (z+L u)
  have heq (w : E d) : z+L w = (z.1,z.2.1,z.2.2+w) := by
    change z+(0,0,w) = _
    exact Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)
  have hd (w) : HasFDerivAt F ((fderiv ℝ g (z+L w)).comp L) w := by
    have hh : z+L w ∈ positions U := by rw [heq]; exact hz
    have hs : DifferentiableAt ℝ g (z+L w) :=
      (ha.smooth.contDiffAt ((opened ho).mem_nhds hh)).differentiableAt_iteratedFDeriv
        (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
    exact hs.hasFDerivAt.comp w (L.hasFDerivAt.const_add z)
  have ht (w) (hw : w ∈ Metric.closedBall (0:E d) 1) :
      ‖fderiv ℝ F w‖ ≤ C n * B * symbolWeight (r-1) (coord d z.2.2) := by
    rw [(hd w).fderiv,heq,mul_assoc]
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    exact (he n _).2.trans (mul_le_mul_of_nonneg_left (hb _ _ hw) (hC n))
  exact (convex_closedBall (0:E d) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (hd w).differentiableAt) ht hv hu

def diff (a : ℝ → PhasePoint d → ℂ) (u v : E d) : Left.Data d → ℂ :=
  (fun t => uncurry a (t+momentumInclusion d u)) - (fun t => uncurry a (t+momentumInclusion d v))

theorem smooth_shift (ha : PhysicalClass U a r) (w : E d) :
    ContDiffOn ℝ ∞ (fun t => uncurry a (t+momentumInclusion d w)) (positions U) := by
  apply ha.smooth.comp (contDiff_id.add contDiff_const).contDiffOn
  intro t ht
  change (t+(0,0,w)).2.1 ∈ U
  simpa using (show t.2.1 ∈ U from ht)

theorem diff_eq (ha : PhysicalClass U a r) (ho : IsOpen U) (hz : z ∈ positions U)
    (n : ℕ) (u v : E d) : iteratedFDeriv ℝ n (diff a u v) z =
      iteratedFDeriv ℝ n (uncurry a) (z+momentumInclusion d u) -
      iteratedFDeriv ℝ n (uncurry a) (z+momentumInclusion d v) := by
  have hs (w) := (ha.smooth_shift w).contDiffAt ((opened ho).mem_nhds hz)
  rw [diff,iteratedFDeriv_sub_apply ((hs _).of_le (by simp)) ((hs _).of_le (by simp)),
    iteratedFDeriv_comp_add_right,iteratedFDeriv_comp_add_right]

end PhysicalClass
end BerryTabor.Canonical.Unity
