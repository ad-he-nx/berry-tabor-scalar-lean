module

public import BerryTabor.ConcentrationCompact

@[expose] public section


/-!
# Summing independent probes in the smooth topology

Only compact-open controls are required. On any fixed ball the tail of
the series has summable bounds for each derivative, while finitely many
earlier terms are uniformly bounded by compactness of the parameter space.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point)
open scoped ContDiff

structure WindowSeries (d n : ℕ) (Ω : Type*) [TopologicalSpace Ω] where
  term : ℕ → Ω → Variation (Point d)
  continuous : ∀ i, Continuous (term i)
  small : ∀ i z, term i z ∈ window d (n+i+1)

namespace WindowSeries

variable {d n : ℕ} {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  (S : WindowSeries d n Ω)

omit [CompactSpace Ω] in
lemma joint (k i : ℕ) :
    Continuous (fun z : Ω × Point d => iteratedFDeriv ℝ k (S.term i z.1).val z.2) :=
  (variation_joint d k).comp (((S.continuous i).comp continuous_fst).prodMk continuous_snd)

lemma local_bounds (k : ℕ) (R : ℝ) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ i z, ∀ x ∈ Metric.ball (0 : Point d) R,
      ‖iteratedFDeriv ℝ k (S.term i z).val x‖ ≤ B i := by
  obtain ⟨m,hm⟩ := exists_nat_gt R
  have hc : IsCompact ((univ : Set Ω) ×ˢ Metric.closedBall (0 : Point d) R) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  choose C hC using fun i => hc.exists_bound_of_continuousOn (S.joint k i).continuousOn
  let B (i : ℕ) := if max k m ≤ i then dyadic (n+i+1) else C i
  refine ⟨B, ?_, ?_⟩
  · have he : B =ᶠ[atTop] fun i => dyadic (n+i+1) :=
      (eventually_ge_atTop (max k m)).mono fun i hi => ite_eq_left hi
    exact (summable_congr_atTop he).mpr (dyadic_tail n).summable
  intro i z x hx
  unfold B
  split_ifs with h
  · exact S.small i z k (by omega) x ((Metric.mem_ball.mp hx).le.trans
      (hm.le.trans (Nat.cast_le.mpr (by omega))))
  exact hC i (z,x) ⟨mem_univ _, Metric.ball_subset_closedBall hx⟩

lemma jet_summable (k : ℕ) (z : Ω) (x : Point d) :
    Summable (fun i => iteratedFDeriv ℝ k (S.term i z).val x) := by
  obtain ⟨B,hB,h⟩ := S.local_bounds k (‖x‖+1)
  exact .of_norm_bounded hB fun i => h i z x (by simp)

lemma summable (z : Ω) (x : Point d) : Summable (fun i => (S.term i z).val x) := by
  obtain ⟨B,hB,h⟩ := S.local_bounds 0 (‖x‖+1)
  refine .of_norm_bounded hB fun i => ?_
  simpa only [norm_iteratedFDeriv_zero] using h i z x (by simp)

lemma derivative (k : ℕ) (z : Ω) (x : Point d) :
    HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ k (S.term i z).val y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (S.term i z).val) x) x := by
  obtain ⟨B,hB,h⟩ := S.local_bounds (k+1) (‖x‖+1)
  have hx : x ∈ Metric.ball (0 : Point d) (‖x‖+1) := by simp
  refine hasFDerivAt_tsum_of_isPreconnected
    (f' := fun i y => fderiv ℝ (iteratedFDeriv ℝ k (S.term i z).val) y)
    hB Metric.isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ hx (S.jet_summable k z x) hx
  · intro i y _
    exact ((S.term i z).smooth.differentiable_iteratedFDeriv (m := k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y).hasFDerivAt
  intro i y hy
  rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
  exact h i z y hy

lemma jets (k : ℕ) (z : Ω) :
    iteratedFDeriv ℝ k (fun y => ∑' i, (S.term i z).val y) =
      fun x => ∑' i, iteratedFDeriv ℝ k (S.term i z).val x := by
  induction k with
  | zero =>
    ext1 x
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ (Point d) ℝ).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_left, ih]
    ext1 x
    simp only [Function.comp_apply, (S.derivative k z x).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k+1) => Point d) ℝ).symm.toContinuousLinearEquiv.map_tsum

lemma smooth (z : Ω) : ContDiff ℝ ∞ (fun x => ∑' i, (S.term i z).val x) := by
  rw [contDiff_iff_continuous_differentiable]
  constructor
  · intro k _
    rw [S.jets k z]
    exact continuous_iff_continuousAt.mpr fun x => (S.derivative k z x).continuousAt
  · intro k _
    rw [S.jets k z]
    exact fun x => (S.derivative k z x).differentiableAt

def total (z : Ω) : Variation (Point d) := ⟨fun x => ∑' i, (S.term i z).val x, S.smooth z⟩

lemma continuous_total : Continuous S.total := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Ω × Point d =>
    iteratedFDeriv ℝ k (fun y => ∑' i, (S.term i z.1).val y) z.2)
  simp_rw [S.jets]
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨B,hB,h⟩ := S.local_bounds k (‖z.2‖+1)
  have he : ContinuousOn (fun p : Ω × Point d =>
      ∑' i, iteratedFDeriv ℝ k (S.term i p.1).val p.2)
      (Prod.snd ⁻¹' Metric.ball 0 (‖z.2‖+1)) :=
    continuousOn_tsum (fun i => (S.joint k i).continuousOn) hB
      (fun i p hp => h i p.1 p.2 hp)
  exact he.continuousAt ((Metric.isOpen_ball.preimage continuous_snd).mem_nhds (by simp))

lemma total_mem (z : Ω) : S.total z ∈ window d n := by
  intro k hk x hx
  change ‖iteratedFDeriv ℝ k (fun y => ∑' i, (S.term i z).val y) x‖ ≤ _
  rw [S.jets k z]
  have hb (i : ℕ) : ‖iteratedFDeriv ℝ k (S.term i z).val x‖ ≤ dyadic (n+i+1) :=
    S.small i z k (by omega) x ((Metric.mem_closedBall.mp hx).trans
      (Nat.cast_le.mpr (by omega)))
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb (dyadic_tail n).summable
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hb (dyadic_tail n).summable).trans_eq
      (dyadic_tail n).tsum_eq)

end WindowSeries
end BerryTabor.Cube

