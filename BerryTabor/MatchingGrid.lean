module

public import BerryTabor.MatchingSites
public import Mathlib.Algebra.Module.ZLattice.Covolume

@[expose] public section


/-!
# Weyl counting for shifted action grids

We use half-open lattice cells of diameter O(h). Their translates are
disjoint and cover all action space. This allows arbitrary h-dependent
shifts, arbitrary positive real Planck constants and regions with
moving boundary. The last case covers moving normal-form corrections.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter ZSpan
open scoped Pointwise Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every bounded action region contains finitely many shifted sites. -/
theorem finite_grid (h : ℝ) (hh : h ≠ 0) (θ : V) {s : Set V} (hs : Bornology.IsBounded s) :
    {m : L | site L h θ m ∈ s}.Finite := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  have hf := setFinite_inter ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)
    (Metric.isBounded_closedBall (x := (0 : V)) (r := ‖h⁻¹‖ * R + ‖θ‖))
  rw [Module.Basis.ofZLatticeBasis_span] at hf
  apply Set.Finite.of_finite_image (f := fun m : L => (m : V)) _ Subtype.val_injective.injOn
  apply hf.subset
  rintro _ ⟨m, hm, rfl⟩
  refine ⟨?_, m.property⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖(m : V)‖ = ‖h⁻¹ • site L h θ m - θ‖ := by rw [site, inv_smul_smul₀ hh, add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hR _ hm) (norm_nonneg _))) _)

open scoped Classical in
/-- Sampling the action region s. The dummy choice for h = 0 or an unbounded
region avoids dependence of the label type on proofs. -/
def grid (h : ℝ) (θ : V) (s : Set V) : Finset L :=
  if hf : {m : L | site L h θ m ∈ s}.Finite then hf.toFinset else ∅

theorem mem_grid {h : ℝ} (hh : h ≠ 0) {θ : V} {s : Set V} (hs : Bornology.IsBounded s)
    (m : L) : m ∈ grid L h θ s ↔ site L h θ m ∈ s := by
  classical
  rw [grid, dite_eq_left (finite_grid L h hh θ hs), Set.Finite.mem_toFinset, mem_ofPred_eq]

private def tile : Set V :=
  fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)

private theorem tile_unique (x : V) : ∃! v : L, (v : V) + x ∈ tile L := by
  have h := exist_unique_vadd_mem_fundamentalDomain
    ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ) x
  rw [Module.Basis.ofZLatticeBasis_span] at h
  exact h

private def pick (h : ℝ) (θ x : V) : L := -(tile_unique L (h⁻¹ • x - θ)).choose

private def cell (h : ℝ) (θ : V) (m : L) : Set V :=
  site L h θ m +ᵥ h • tile L

private theorem cell_iff {h : ℝ} (hh : 0 < h) (θ x : V) (m : L) :
    x ∈ cell L h θ m ↔ pick L h θ x = m := by
  let y := h⁻¹ • x - θ
  have hu : (-(m : V) + y ∈ tile L) ↔ pick L h θ x = m := by
    have he := tile_unique L y
    change ((↑(-m : L) : V) + y ∈ tile L) ↔ -he.choose = m
    constructor
    · intro hm
      rw [← he.choose_spec.2 (-m) hm, neg_neg]
    · intro heq
      rw [← heq, neg_neg]
      exact he.choose_spec.1
  rw [← hu]
  rw [cell, Set.mem_vadd_set]
  constructor
  · rintro ⟨v, hv, heq⟩
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hv
    change h • ((m : V) + θ) + h • z = x at heq
    unfold y
    rw [← heq, ← smul_add, inv_smul_smul₀ hh.ne']
    convert hz using 1
    abel
  · intro hm
    refine ⟨h • (-(m : V) + y), smul_mem_smul_set hm, ?_⟩
    change h • ((m : V) + θ) + _ = x
    unfold y
    rw [← smul_add, show (m : V) + θ + (-(m : V) + (h⁻¹ • x - θ)) = h⁻¹ • x by abel,
      smul_inv_smul₀ hh.ne']

private theorem pick_close :
    ∃ R : ℝ, ∀ {h : ℝ}, 0 < h → ∀ θ x : V, ‖site L h θ (pick L h θ x) - x‖ ≤ h * R := by
  obtain ⟨R, hR⟩ := (fundamentalDomain_isBounded
    ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)).exists_norm_le
  refine ⟨R, ?_⟩
  intro h hh θ x
  obtain ⟨v, hv, heq⟩ := Set.mem_vadd_set.mp ((cell_iff L hh θ x _).mpr rfl)
  obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hv
  change site L h θ (pick L h θ x) + h • z = x at heq
  rw [norm_sub_rev, sub_eq_iff_eq_add'.mpr heq.symm, norm_smul, Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left (hR _ hz) hh.le

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

private theorem cell_measurable (h : ℝ) (θ : V) (m : L) :
    MeasurableSet (cell L h θ m) :=
  ((fundamentalDomain_measurableSet _).const_smul₀ h).const_vadd _

private theorem cell_volume {h : ℝ} (hh : 0 < h) (θ : V) (m : L) :
    μ.real (cell L h θ m) = h ^ Module.finrank ℝ V * ZLattice.covolume L μ := by
  rw [measureReal_def, cell, measure_vadd, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hh _)]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ)]
  rfl

private theorem cell_finite (h : ℝ) (θ : V) (m : L) : μ (cell L h θ m) ≠ ⊤ := by
  rw [cell, measure_vadd, Measure.addHaar_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (fundamentalDomain_isBounded ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)).measure_lt_top.ne

private def region (h : ℝ) (θ : V) (s : Set V) : Set V :=
  ⋃ m ∈ grid L h θ s, cell L h θ m

omit [MeasurableSpace V] [BorelSpace V] in
private theorem region_iff {h : ℝ} (hh : 0 < h) (θ x : V) {s : Set V}
    (hs : Bornology.IsBounded s) :
    x ∈ region L h θ s ↔ site L h θ (pick L h θ x) ∈ s := by
  simp only [region, mem_iUnion, cell_iff L hh, mem_grid L hh.ne' hs]
  simp

private theorem region_measurable (h : ℝ) (θ : V) (s : Set V) :
    MeasurableSet (region L h θ s) :=
  (grid L h θ s).finite_toSet.measurableSet_biUnion (fun m _ => cell_measurable L h θ m)

private theorem region_volume {h : ℝ} (hh : 0 < h) (θ : V) (s : Set V) :
    μ.real (region L h θ s) =
      h ^ Module.finrank ℝ V * (grid L h θ s).card * ZLattice.covolume L μ := by
  have hd : (↑(grid L h θ s) : Set L).PairwiseDisjoint (cell L h θ) := by
    intro m _ n _ hmn
    exact Set.disjoint_left.mpr fun x hx hy => hmn
      (((cell_iff L hh θ x m).mp hx).symm.trans ((cell_iff L hh θ x n).mp hy))
  rw [region, measureReal_biUnion_finset hd (fun m _ => cell_measurable L h θ m)
    (fun m _ => cell_finite L μ h θ m)]
  simp only [cell_volume L μ hh, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Weyl law with an h-dependent bounded family of regions. Membership
must stabilize along converging base points, away from a fixed null set.
No hypothesis about the motion of the shifts is used. -/
theorem tendsto_grid (θ : ℝ → V) (s : ℝ → Set V) (S : Set V)
    (hS : MeasurableSet S) (hb : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      s h ⊆ Metric.closedBall 0 K)
    (hs : ∀ᵐ x ∂μ, ∀ y : ℝ → V, Tendsto y (𝓝[>] 0) (𝓝 x) →
      ∀ᶠ h : ℝ in 𝓝[>] 0, (y h ∈ s h ↔ x ∈ S)) :
    Tendsto (fun h => h ^ Module.finrank ℝ V * ((grid L h (θ h) (s h)).card : ℝ))
      (𝓝[>] 0) (𝓝 (μ.real S / ZLattice.covolume L μ)) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨R, hR⟩ := pick_close L
  let A (h : ℝ) := region L h (θ h) (s h)
  let B := Metric.closedBall (0 : V) (1 + K)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hhR : Tendsto (fun h : ℝ => h * R) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := (𝓝 0)))).mul_const R
  have hAB : ∀ᶠ h : ℝ in 𝓝[>] 0, A h ⊆ B := by
    filter_upwards [hK, self_mem_nhdsWithin, hhR.eventually (gt_mem_nhds zero_lt_one)]
      with h hsub hpos hsmall x hx
    have hm := hsub ((region_iff L hpos _ x (Metric.isBounded_closedBall.subset hsub)).mp hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    rw [show B = _ from rfl, Metric.mem_closedBall, dist_zero_right]
    have hc := hR hpos (θ h) x
    rw [norm_sub_rev] at hc
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (hc.trans (le_of_lt hsmall)) hm)
  have hlim : Tendsto (fun h => μ.real (A h)) (𝓝[>] 0) (𝓝 (μ.real S)) := by
    have hA (h) : MeasurableSet (A h) := region_measurable L _ _ _
    simp_rw [← integral_indicator_one (μ := μ) (hA _), ← integral_indicator_one (μ := μ) hS]
    apply tendsto_integral_filter_of_dominated_convergence (B.indicator 1)
    · exact Eventually.of_forall fun h => (measurable_const.indicator (hA h)).aestronglyMeasurable
    · filter_upwards [hAB] with h hsub
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ A h
      · simp [hx, hsub hx]
      · by_cases hy : x ∈ B <;> simp [hx, hy]
    · exact (integrable_indicator_iff hB).mpr
        (integrableOn_const (isCompact_closedBall (0 : V) (1 + K)).measure_lt_top.ne)
    · filter_upwards [hs] with x hx
      let y (h) := site L h (θ h) (pick L h (θ h) x)
      have hy : Tendsto y (𝓝[>] 0) (𝓝 x) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhR
          (Eventually.of_forall fun h => norm_nonneg _) (Eventually.mono (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin)
            fun h hpos => hR hpos (θ h) x)
      apply tendsto_const_nhds.congr'
      filter_upwards [hx y hy, self_mem_nhdsWithin, hK] with h he hpos hsub
      have hiff : x ∈ A h ↔ x ∈ S :=
        (region_iff L hpos _ x (Metric.isBounded_closedBall.subset hsub)).trans he
      by_cases hm : x ∈ S
      · rw [indicator_of_mem hm, indicator_of_mem (hiff.mpr hm)]
      · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.mp hm)]
  apply (hlim.div_const (ZLattice.covolume L μ)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hpos
  rw [show A h = _ from rfl, region_volume L μ hpos, mul_div_cancel_right₀ _
    (ZLattice.covolume_ne_zero L μ)]

/-- A fixed Jordan region, including sampling exactly on the boundary. -/
theorem tendsto_grid_fixed (θ : ℝ → V) {S : Set V} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (hs : μ (frontier S) = 0) :
    Tendsto (fun h => h ^ Module.finrank ℝ V * ((grid L h (θ h) S).card : ℝ))
      (𝓝[>] 0) (𝓝 (μ.real S / ZLattice.covolume L μ)) := by
  obtain ⟨K, hK⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  apply tendsto_grid L μ θ (fun _ => S) S hS ⟨K, Eventually.of_forall fun _ => hK⟩
  have ha : ∀ᵐ x ∂μ, x ∉ frontier S := by simpa [ae_iff]
  filter_upwards [ha] with x hx
  intro y hy
  by_cases hm : x ∈ S
  · have hi : x ∈ interior S := by
      by_contra hn
      exact hx ⟨subset_closure hm, hn⟩
    exact (hy.eventually (mem_interior_iff_mem_nhds.mp hi)).mono fun _ hz => iff_of_true hz hm
  · have ho : x ∉ closure S := fun hc => hx ⟨hc, fun hi => hm (interior_subset hi)⟩
    exact (hy.eventually (isClosed_closure.isOpen_compl.mem_nhds ho)).mono fun _ hz =>
      iff_of_false (fun h => hz (subset_closure h)) hm

end BerryTabor.Matching
