module

public import BerryTabor.MatchingProjection
public import BerryTabor.RarePrincipal

@[expose] public section


/-!
# Absolute continuity and null frontiers for action bands

Near any point with nonzero first partial, the projection estimate on a
closed ball controls the preimage of a Lebesgue null set. Second
countability and the nullity of the remaining critical region suffice
for global absolute continuity. No common lower bound is needed.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

noncomputable section

namespace BerryTabor.Batch
open Rare.Box (Point partial₀ axis)

variable {d : ℕ} [NeZero d] {H : Point d → ℝ}

theorem projection_ac_of_restrict {U : Set (Point d)} (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume.restrict U, partial₀ H x ≠ 0) :
    (volume.restrict U).map H ≪ volume := by
  have hc : Continuous (partial₀ H) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  let G := {x | partial₀ H x ≠ 0}
  have ho : IsOpen G := isOpen_ne_fun hc continuous_const
  have hz : volume.restrict U Gᶜ = 0 := ae_iff.mp hne
  have ha : Pi.single (0 : Fin d) (1 : ℝ) = axis d := by
    ext i
    rw [Pi.single_apply]
    have h : i = 0 ↔ i.val = 0 := Fin.ext_iff
    simp only [axis,h]
  apply Measure.AbsolutelyContinuous.mk
  intro t ht hn
  rw [Measure.map_apply hf.continuous.measurable ht]
  have hr : volume (H ⁻¹' t ∩ G) = 0 := by
    apply measure_null_of_locally_null
    intro x hx
    obtain ⟨r,hp,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx.2)
    obtain ⟨K,_,hk⟩ := Matching.convex_projection_bound volume
      (ContinuousLinearEquiv.refl ℝ (Point d)) (hf.of_le (by simp))
      (isCompact_closedBall x r) (convex_closedBall x r) 0 (fun y hy => by
        rw [Pi.basisFun_apply,ha]
        exact (show fderiv ℝ H y (axis d) ≠ 0 from hs hy))
    refine ⟨_, inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x hp), ?_⟩
    have hzero : volume (H ⁻¹' t ∩ Metric.closedBall x r) = 0 :=
      le_zero_iff.mp ((hk t ht).trans_eq (by rw [hn,mul_zero]))
    exact measure_mono_null (t := H ⁻¹' t ∩ Metric.closedBall x r) (fun _ h => ⟨h.1.1,h.2⟩) hzero
  refine measure_mono_null ?_ (measure_union_null (Measure.absolutelyContinuous_restrict hr) hz)
  intro x hx
  by_cases hg : x ∈ G
  · exact Or.inl ⟨hx,hg⟩
  · exact Or.inr hg

theorem projection_ac (hf : ContDiff ℝ ∞ H) (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) :
    volume.map H ≪ volume := by
  simpa only [Measure.restrict_univ] using
    (projection_ac_of_restrict (U := univ) hf (ae_restrict_of_ae hne))

theorem frontier_null_of_restrict {a b : ℝ} (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume.restrict (H ⁻¹' Icc a b), partial₀ H x ≠ 0) :
    volume (frontier (H ⁻¹' Icc a b)) = 0 := by
  have hc : IsClosed (H ⁻¹' Icc a b) := isClosed_Icc.preimage hf.continuous
  have hi : frontier (H ⁻¹' Icc a b) ⊆ H ⁻¹' Icc a b :=
    frontier_subset_closure.trans_eq hc.closure_eq
  rw [← Set.inter_eq_left.mpr hi, ← Measure.restrict_apply isClosed_frontier.measurableSet]
  apply measure_mono_null (hf.continuous.frontier_preimage_subset _)
  rw [← Measure.map_apply hf.continuous.measurable isClosed_frontier.measurableSet]
  apply projection_ac_of_restrict hf hne
  rcases le_or_gt a b with hab|hab
  · rw [frontier_Icc hab]
    exact ((finite_singleton b).insert a).measure_zero _
  · simp [Icc_eq_empty_of_lt hab]

theorem frontier_null (hf : ContDiff ℝ ∞ H) (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0)
    (a b : ℝ) : volume (frontier (H ⁻¹' Icc a b)) = 0 :=
  frontier_null_of_restrict hf (ae_restrict_of_ae hne)

end BerryTabor.Batch
