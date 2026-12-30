module

public import BerryTabor.ConcentrationMetric
public import BerryTabor.ConcentrationCountable

@[expose] public section


/-!
# Completeness of the additive group of smooth variations

A fast subsequence has successive differences in the shrinking smooth
windows. Summing these differences gives a smooth candidate limit.
Each derivative converges to the corresponding derivative of that sum,
and the original Cauchy estimates then give convergence in the metric.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point)
open scoped ContDiff

variable {d : ℕ}

private theorem subseq_limit (u : ℕ → Variation (Point d))
    (hu : ∀ i, u (i+1) - u i ∈ window d (0+i+1)) :
    ∃ a : Variation (Point d), ∀ (k : ℕ) (x : Point d),
      Tendsto (fun i => iteratedFDeriv ℝ k (u i).val x) atTop
        (𝓝 (iteratedFDeriv ℝ k a.val x)) := by
  let S : WindowSeries d 0 Unit :=
    ⟨fun i _ => u (i+1) - u i,fun _ => continuous_const,fun i _ => hu i⟩
  refine ⟨u 0 + S.total (),fun k x => ?_⟩
  have he (i) :
      iteratedFDeriv ℝ k (S.term i ()).val x =
        iteratedFDeriv ℝ k (u (i+1)).val x - iteratedFDeriv ℝ k (u i).val x := by
    change iteratedFDeriv ℝ k (u (i+1) - u i).val x = _
    rw [val_sub,iteratedFDeriv_sub ((u _).smooth.of_le (by simp))
      ((u _).smooth.of_le (by simp)),Pi.sub_apply]
  have hh := (S.jet_summable k () x).hasSum.tendsto_sum_nat
  simp_rw [he] at hh
  have hd := (tendsto_const_nhds (x := iteratedFDeriv ℝ k (u 0).val x)).add hh
  rw [val_add,iteratedFDeriv_add ((u 0).smooth.of_le (by simp))
    ((S.total ()).smooth.of_le (by simp)),Pi.add_apply]
  change Tendsto _ _ (𝓝 (_ + iteratedFDeriv ℝ k (fun y => ∑' i, (S.term i ()).val y) x))
  rw [S.jets]
  simp_rw [he]
  simpa only [Finset.sum_range_sub (fun i => iteratedFDeriv ℝ k (u i).val x),
    add_sub_cancel] using hd

instance : CompleteSpace (Variation (Point d)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f,hf,hs⟩ := hu.subseq_mem fun n =>
    Metric.dist_mem_uniformity (dyadic_pos (0+n+1))
  obtain ⟨a,ha⟩ := subseq_limit (u ∘ f) fun i => of_jetDist_lt _ _ (hs i)
  refine ⟨a,Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := (dyadic_tendsto_zero.eventually (gt_mem_nhds hε)).exists
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (dyadic n) (dyadic_pos n)
  refine ⟨N,fun m hm => lt_of_le_of_lt (jetDist_le_of_window (u m) a ?_) hn⟩
  intro k hk x hx
  rw [val_sub,iteratedFDeriv_sub ((u m).smooth.of_le (by simp))
    (a.smooth.of_le (by simp)),Pi.sub_apply]
  apply le_of_tendsto ((tendsto_const_nhds (x := iteratedFDeriv ℝ k (u m).val x)).sub
    (ha k x)).norm
  filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop N)] with i hi
  have he := of_jetDist_lt (u m) (u (f i)) (hN m hm _ hi) k hk x hx
  rw [val_sub,iteratedFDeriv_sub ((u m).smooth.of_le (by simp))
    ((u (f i)).smooth.of_le (by simp)),Pi.sub_apply] at he
  exact he

variable (W : Set (Point d))

def supportGroup : AddSubgroup (Variation (Point d)) where
  carrier := supported W
  add_mem' := by
    intro a b ha hb x hx
    change a.val x + b.val x = 0
    rw [ha x hx,hb x hx,zero_add]
  neg_mem' := by
    intro a ha x hx
    change -a.val x = 0
    rw [ha x hx,neg_zero]
  zero_mem' := fun _ _ => rfl

instance : AddCommGroup ↥(supported W) :=
  inferInstanceAs (AddCommGroup ↥(supportGroup W))

instance : IsIsometricVAdd ↥(supported W) ↥(supported W) := by
  refine ⟨fun f => isometry_iff_dist_eq.mpr fun g h => ?_⟩
  exact dist_add_left f.val g.val h.val

instance : IsTopologicalAddGroup ↥(supported W) :=
  inferInstanceAs (IsTopologicalAddGroup ↥(supportGroup W))

theorem supported_closed : IsClosed (supported W) := by
  have he : supported W =
      ⋂ x ∈ Wᶜ, {a : Variation (Point d) | a.val x = 0} := by
    ext a
    simp [supported]
  rw [he]
  refine isClosed_biInter fun x _ => isClosed_eq ?_ continuous_const
  exact (variation_joint d).continuous.comp (continuous_id.prodMk continuous_const)

instance : CompleteSpace ↥(supported W) := (supported_closed W).completeSpace_coe

end BerryTabor.Cube

