module

public import BerryTabor.MatchingRegular

@[expose] public section


/-!
# Rational action cubes

Even when the chosen lattice coordinates are not orthonormal, their
rational closed cubes are a countable fine family of Jordan regions.
Thus a local admissibility condition at almost every action suffices for
finite disjoint approximation. This also supplies a countable index for
the simultaneous probabilistic statements.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter Metric
open scoped Topology Function

abbrev CubeIndex (ι : Type) := (ι → ℚ) × {t : ℚ // 0 < t}

variable {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] (ι → ℝ))

/-- A rational center and a positive rational half-width specify a cube. -/
def cube (i : CubeIndex ι) : Set V :=
  e ⁻¹' closedBall (fun j => (i.1 j : ℝ)) (i.2.val : ℝ)

theorem cube_compact (i : CubeIndex ι) : IsCompact (cube e i) :=
  e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

theorem cube_jordan [Nonempty ι] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (i : CubeIndex ι) : μ (frontier (cube e i)) = 0 := by
  let c : ι → ℝ := fun j => (i.1 j : ℝ)
  let t := (i.2.val : ℝ)
  have ht : 0 < t := Rat.cast_pos.mpr i.2.property
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hz := (μ.map e).addHaar_sphere c t
  rw [Measure.map_apply e.continuous.measurable isClosed_sphere.measurableSet,
    ← frontier_closedBall c ht.ne'] at hz
  change μ (frontier (e.toHomeomorph ⁻¹' closedBall c t)) = 0
  rw [← Homeomorph.preimage_frontier]
  exact hz

private theorem coord_dist {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : U ≃L[ℝ] W) (x y : U) :
    dist (f x) (f y) ≤ (‖f.toContinuousLinearMap‖ + 1) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (f.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- A bound for the ratio of outer and inner radii, independent of the
center, size or position of the sampled cube. -/
def cubeRatio := 2 * (‖e.symm.toContinuousLinearMap‖ + 1) * (‖e.toContinuousLinearMap‖ + 1)

theorem cubeRatio_pos : 0 < cubeRatio e := by unfold cubeRatio; positivity

/-- Admissibility is required only inside one neighborhood of x. -/
theorem cubes_fine (P : Set V → Prop) (x : V)
    (hl : ∃ U ∈ 𝓝 x, ∀ i, cube e i ⊆ U → P (cube e i)) :
    FineAt P (cubeRatio e) x := by
  obtain ⟨U, hU, hgood⟩ := hl
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  intro ε hε
  let A := ‖e.toContinuousLinearMap‖ + 1
  let B := ‖e.symm.toContinuousLinearMap‖ + 1
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (show 0 < min ε δ / (2 * B) by positivity)
  have hden : DenseRange (fun q : ι → ℚ => fun j => (q j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hden.exists_dist_lt (e x) ht
  let i : CubeIndex ι := (q, ⟨t, Rat.cast_pos.mp ht⟩)
  let z : ι → ℝ := fun j => (q j : ℝ)
  let r := 2 * B * t
  have hr : r ≤ min ε δ := by
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ (by positivity)).mp ht').le
  have ho : cube e i ⊆ closedBall x r := by
    intro w hw
    have hz : dist (e w) z ≤ t := mem_closedBall.mp hw
    have hzx : dist z (e x) < t := (dist_comm _ _).trans_lt hq
    have hc := coord_dist e.symm (e w) (e x)
    rw [e.symm_apply_apply, e.symm_apply_apply] at hc
    apply mem_closedBall.mpr
    apply hc.trans
    calc
      B * dist (e w) (e x) ≤ B * (t + (t : ℝ)) :=
        mul_le_mul_of_nonneg_left ((dist_triangle _ z _).trans (add_le_add hz hzx.le)) hB.le
      _ = r := by unfold r; ring
  refine ⟨cube e i, r, e.symm z, by unfold r; positivity, hr.trans (min_le_left _ _),
    (cube_compact e i).isClosed,
    hgood i (ho.trans ((closedBall_subset_closedBall (hr.trans (min_le_right _ _))).trans hball)),
    ?_, ho⟩
  intro w hw
  change e w ∈ closedBall z t
  have hc := coord_dist e w (e.symm z)
  rw [e.apply_symm_apply] at hc
  apply mem_closedBall.mpr
  refine hc.trans ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) hA.le).trans ?_)
  change A * (2 * B * t / (2 * B * A)) ≤ t
  exact le_of_eq (by field_simp)

end BerryTabor.Matching
