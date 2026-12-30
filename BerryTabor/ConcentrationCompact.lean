module

public import BerryTabor.ConcentrationUnitBorel

@[expose] public section


/-!
# Compact supports and neighborhoods in the smooth topology

For the intersection of countably many prevalent sets we will choose the
i-th compact probe inside a neighborhood controlling all derivatives through
order N+i+1 on the ball of the same radius.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology TopologicalSpace
open Rare.Box (Point)

variable {d n : ℕ}

theorem variation_eq {f g : Variation (Point d)} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  exact Variation.mk.injEq _ _ _ _ |>.mpr h

/-- On a compact family, countably many function values determine the entire topology. -/
theorem compact_secondCountable {K : Set (Variation (Point d))} (hK : IsCompact K) :
    SecondCountableTopology K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (z : K) (i : ℕ) := z.val.val (denseSeq (Point d) i)
  have hc : Continuous f := continuous_pi fun i =>
    (variation_joint d).continuous.comp (continuous_subtype_val.prodMk continuous_const)
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (variation_eq ((denseRange_denseSeq (Point d)).equalizer
      x.val.smooth.continuous y.val.smooth.continuous he))
  exact (hc.isClosedEmbedding hi).isEmbedding.secondCountableTopology

def window (d n : ℕ) : Set (Variation (Point d)) :=
  {H | ∀ k : ℕ, k ≤ n → ∀ x ∈ Metric.closedBall (0 : Point d) n,
    ‖iteratedFDeriv ℝ k H.val x‖ ≤ dyadic n}

theorem window_mem (d n : ℕ) : window d n ∈ 𝓝 0 := by
  have he (k : ℕ) : ∀ᶠ H : Variation (Point d) in 𝓝 0,
      ∀ x ∈ Metric.closedBall (0 : Point d) n, ‖iteratedFDeriv ℝ k H.val x‖ ≤ dyadic n := by
    let V := {z : Variation (Point d) × Point d | ‖iteratedFDeriv ℝ k z.1.val z.2‖ < dyadic n}
    have hv : IsOpen V := isOpen_lt ((variation_joint d k).norm) continuous_const
    have hs : ({0} : Set (Variation (Point d))) ×ˢ Metric.closedBall (0 : Point d) n ⊆ V := by
      rintro ⟨H,x⟩ ⟨hH,_⟩
      change H = 0 at hH
      subst H
      change ‖iteratedFDeriv ℝ k (fun _ : Point d => (0 : ℝ)) x‖ < dyadic n
      simp only [iteratedFDeriv_fun_zero, norm_zero]
      exact dyadic_pos n
    obtain ⟨U,W,hU,_,hu,hw,h⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_closedBall _ _) hv hs
    filter_upwards [hU.mem_nhds (hu (mem_singleton _))] with H hH
    exact fun x hx => (show _ < dyadic n from h (a := (H,x)) ⟨hH,hw hx⟩).le
  filter_upwards [eventually_all_finite (finite_Iic n) |>.mpr (fun i _ => he i)] with H hH
  exact hH

theorem window_tendsto {F : ℕ → Variation (Point d)} (hF : ∀ i, F i ∈ window d i) :
    Tendsto F atTop (𝓝 0) := by
  have he : IsInducing (Variation.jets (E := Point d)) := ⟨rfl⟩
  apply he.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun k => ?_
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K hK => ?_
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨m,hm⟩ := exists_nat_gt R
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [dyadic_tendsto_zero.eventually (gt_mem_nhds hε),
    eventually_ge_atTop k, eventually_ge_atTop m] with i hi hk hi'
  intro x hx
  change dist (iteratedFDeriv ℝ k (fun _ : Point d => (0 : ℝ)) x)
    (iteratedFDeriv ℝ k (F i).val x) < ε
  rw [iteratedFDeriv_fun_zero, dist_zero_left]
  exact (hF i k hk x ((Metric.mem_ball.mp (hR hx)).le.trans
    (hm.le.trans (Nat.cast_le.mpr hi')))).trans_lt hi

theorem window_subset {U : Set (Variation (Point d))} (hU : U ∈ 𝓝 0) :
    ∃ n, window d n ⊆ U := by
  by_contra! h
  choose F hw ho using fun n => Set.not_subset.mp (h n)
  obtain ⟨i,hi⟩ := ((window_tendsto hw).eventually hU).exists
  exact ho i hi

lemma dyadic_tail (n : ℕ) :
    HasSum (fun i : ℕ => dyadic (n+i+1)) (dyadic n) := by
  have he (i : ℕ) : dyadic (n+i+1) = dyadic (n+1) * (1/2:ℝ)^i := by
    rw [show n+i+1 = n+1+i by omega,dyadic,dyadic,pow_add,div_pow,one_pow,mul_one_div,div_div]
  simp_rw [he]
  have hh := (hasSum_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)).mul_left (dyadic (n+1))
  convert hh using 1
  unfold dyadic
  rw [pow_succ]
  field_simp
  ring

end BerryTabor.Cube

