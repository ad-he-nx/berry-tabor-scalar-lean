module

public import BerryTabor.MatchingJacobian
public import BerryTabor.MatchingTorusPhase

@[expose] public section


/-!
# Bounded projection of a regular action cube

After replacing one coordinate by H, the image of the actions mapping
to S lies in a product of S with a bounded transverse box. Haar uniqueness
and the product formula for volume therefore give a uniform bound by a
constant times the one-dimensional measure of S.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Function

section Normed

variable {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : V ≃L[ℝ] (ι → ℝ))

private theorem strip_volume (i : ι) (M : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t : Set ℝ, MeasurableSet t → ∀ A : Set V,
      (∀ y ∈ A, e y i ∈ t) → (∀ y ∈ A, ‖e y‖ ≤ M) → μ A ≤ C * volume t := by
  classical
  let : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let k := (μ.map e).addHaarScalarFactor volume
  let I := Icc (-M) M
  let D := ∏ _j ∈ Finset.univ.erase i, volume I
  have hd : D ≠ ∞ := ENNReal.prod_ne_top fun _ _ => measure_Icc_lt_top.ne
  refine ⟨k * D, ENNReal.mul_ne_top ENNReal.coe_ne_top hd, ?_⟩
  intro t ht A hA hB
  let J (j : ι) := if j = i then t else I
  have hm : MeasurableSet (Set.univ.pi J) := by
    apply MeasurableSet.univ_pi
    intro j
    unfold J
    split_ifs
    · exact ht
    · exact measurableSet_Icc
  have hr : A ⊆ e ⁻¹' Set.univ.pi J := by
    intro y hy j _
    unfold J
    split_ifs with he
    · rw [he]; exact hA y hy
    · exact abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
        ((norm_le_pi_norm _ j).trans (hB y hy)))
  have hp : (∏ j, volume (J j)) = D * volume t := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hi : J i = t := by simp [J]
    rw [hi]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [J, (Finset.mem_erase.mp hj).1]
  apply (measure_mono hr).trans
  rw [← Measure.map_apply e.continuous.measurable hm,
    Measure.isAddLeftInvariant_eq_smul (μ.map e) volume, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, volume_pi_pi, hp, mul_assoc]

variable [FiniteDimensional ℝ V]

/-- On every convex compact set with a nonvanishing directional derivative,
the projected volume has a bounded density. This version gives the estimate
on measurable energy sets directly. -/
theorem convex_projection_bound {H : V → ℝ} (hH : ContDiff ℝ 1 H)
    {R : Set V} (hR : IsCompact R) (hcv : Convex ℝ R) (i : ι)
    (hreg : ∀ x ∈ R, fderiv ℝ H x (e.symm (Pi.basisFun ℝ ι i)) ≠ 0) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ t : Set ℝ, MeasurableSet t → μ (H ⁻¹' t ∩ R) ≤ K * volume t := by
  classical
  let ℓ : V →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let v := e.symm (Pi.basisFun ℝ ι i)
  have hv : ℓ v = 1 := by
    change e (e.symm _) i = _
    simp
  have hn (x : V) (hx : x ∈ R) : fderiv ℝ H x v ≠ 0 :=
    hreg x hx
  obtain ⟨c, hc, hvol⟩ := replaceCoord_volume H ℓ v μ hR hcv hv hH hn
  let F := replaceCoord H ℓ v
  have hF : Continuous F :=
    continuous_id.add ((hH.continuous.sub ℓ.continuous).smul continuous_const)
  obtain ⟨M, hM⟩ := (hR.image (e.continuous.comp hF)).isBounded.exists_norm_le
  obtain ⟨C, hC, hstrip⟩ := strip_volume μ e i M
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  refine ⟨(ENNReal.ofReal c)⁻¹ * C,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc') hC, ?_⟩
  intro t ht
  let T := H ⁻¹' t ∩ R
  have him : μ (F '' T) ≤ C * volume t := by
    apply hstrip t ht
    · rintro _ ⟨x, hx, rfl⟩
      change ℓ (replaceCoord H ℓ v x) ∈ t
      rw [replaceCoord_apply H ℓ v hv]
      exact hx.1
    · rintro _ ⟨x, hx, rfl⟩
      exact hM _ ⟨x, hx.2, rfl⟩
  have ht' : MeasurableSet T := (hH.continuous.measurable ht).inter hR.measurableSet
  calc
    μ T = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * μ T) :=
      (ENNReal.inv_mul_cancel_left hc' ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal c)⁻¹ * (C * volume t) :=
      mul_le_mul_right ((hvol T inter_subset_right ht').trans him) _
    _ = _ := (mul_assoc _ _ _).symm

end Normed

variable {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : V ≃L[ℝ] (ι → ℝ)) [FiniteDimensional ℝ V]

theorem regular_projection_bound {H : V → ℝ} (hH : ContDiff ℝ 1 H)
    {R : Set V} (hR : IsCompact R) (hcv : Convex ℝ R) (hreg : RegularOn e H R) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ t : Set ℝ, MeasurableSet t → μ (H ⁻¹' t ∩ R) ≤ K * volume t := by
  obtain ⟨i, m, hm, hder⟩ := hreg
  exact convex_projection_bound μ e hH hR hcv i
    (fun x hx => abs_pos.mp ((Rat.cast_pos.mpr hm).trans_le (hder x hx)))

/-- Adding the bounds on the constituent regions gives a bound for their
union. Pairwise disjointness is unnecessary for this estimate. -/
theorem cubes_projection_bound (L : Submodule ℤ V)
    {H : V → ℝ} (hH : ContDiff ℝ 1 H) {n : ℕ} (q : Fin n → CubeIndex ι)
    (hreg : ∀ j, RegularOn e H (cube e (q j))) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ actionProjection L μ H (⋃ j, cube e (q j)) ≤ K • volume := by
  have hcv (j : Fin n) : Convex ℝ (cube e (q j)) :=
    (convex_closedBall _ _).linear_preimage e.toLinearEquiv.toLinearMap
  choose K hk hu using fun j => regular_projection_bound μ e hH (cube_compact e (q j))
    (hcv j) (hreg j)
  let c := ENNReal.ofReal (ZLattice.covolume L μ)⁻¹
  refine ⟨c * ∑ j, K j, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr fun j _ => hk j), Measure.le_iff.mpr ?_⟩
  intro t ht
  rw [actionProjection, Measure.smul_apply, smul_eq_mul, Measure.map_apply hH.continuous.measurable ht,
    Measure.restrict_apply (hH.continuous.measurable ht), inter_iUnion,
    Measure.smul_apply, smul_eq_mul, mul_assoc, Finset.sum_mul]
  exact mul_le_mul_right ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun j _ => hu j t ht)) _

end BerryTabor.Matching
