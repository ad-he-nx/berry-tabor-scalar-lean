module

public import BerryTabor.Subinterval

@[expose] public section


/-! # At each interior origin, omitted energies eventually leave every test support -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open scoped ENNReal Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H F : ℝ → ℝ}
    {a b c e u v : ℝ} {Y : ℝ → Spectrum} {d : ℕ}


theorem portion_eventually (hd : 0 < d) {F : ℝ → ℝ} (hf : MonotoneOn F (Icc a b))
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) {y : ℝ} (hy : y ∈ Ioo (F c) (F e))
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, (Y h).level i ∈ Icc a b) (p : Test) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, unfoldedTest p ((Y h).portion (Icc c e)) F (h^d) y =
      unfoldedTest p (Y h) F (h^d) y := by
  obtain ⟨R,hR,hout⟩ := p.exists_radius
  have ht : Tendsto (fun h : ℝ => R*h^d) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hd.ne'] using (((tendsto_id (α := ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := 0))).pow d).const_mul R
  filter_upwards [hY,ht.eventually (gt_mem_nhds (sub_pos.mpr hy.1)),
    ht.eventually (gt_mem_nhds (sub_pos.mpr hy.2)),self_mem_nhdsWithin] with h hh hl hu hpos
  apply Spectrum.portion_test
  intro i hi
  apply hout
  change 0 < h at hpos
  rw [abs_div,abs_of_pos (pow_pos hpos _),lt_div_iff₀ (pow_pos hpos _),lt_abs]
  simp only [mem_Icc,not_and_or,not_le] at hi
  rcases hi with hi|hi

  · right
    have h' := hf (hh i) hc hi.le
    change R*h^d < y-F c at hl
    linarith
  left
  have h' := hf he (hh i) hi.le
  change R*h^d < F e-y at hu
  linarith

theorem portion_average (hd : 0 < d) {F : ℝ → ℝ} (hf : MonotoneOn F (Icc a b))
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hu : F c < F e)
    (hY : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, (Y h).level i ∈ Icc a b) (p : Test) :
    Tendsto (fun h => Counting.W (intervalLaw F hu (Y h) (h^d)) (Counting.coord p) -
      Counting.W (intervalLaw F hu ((Y h).portion (Icc c e)) (h^d)) (Counting.coord p))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let ν := uniformBand (F c) (F e)
  have : IsProbabilityMeasure ν := (Band.physical hu).prob
  let D (h y : ℝ) := unfoldedTest p (Y h) F (h^d) y -
    unfoldedTest p ((Y h).portion (Icc c e)) F (h^d) y
  have ho : ∀ᵐ y ∂ν, y ∈ Ioo (F c) (F e) := by
    unfold ν uniformBand
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    rw [ae_iff,Measure.smul_apply]
    rw [show (volume.restrict (Ioo (F c) (F e))) {x | x ∉ Ioo (F c) (F e)} = 0 from ae_restrict_mem measurableSet_Ioo,smul_zero]
  have ht : Tendsto (fun h => ∫ y, D h y ∂ν) (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ν)) := by

    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun h => ((unfoldedTest_cont _ _ _ _).sub
        (unfoldedTest_cont _ _ _ _)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · refine .of_forall fun h => .of_forall fun y => ?_
      obtain ⟨hl,hu'⟩ := unfoldedTest_mem p (Y h) F (h^d) y
      obtain ⟨hl',hu''⟩ := unfoldedTest_mem p ((Y h).portion (Icc c e)) F (h^d) y
      unfold D
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    filter_upwards [ho] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [portion_eventually hd hf hc he hy hY p] with h hh
    simp [D,hh]
  rw [integral_zero] at ht
  apply ht.congr
  intro h
  have hi (P : Spectrum) := integrable_unit (μ := ν)
    (unfoldedTest_cont p P F (h^d)).measurable (unfoldedTest_mem _ _ _ _)
  rw [interval_functional,interval_functional,← integral_sub (hi _) (hi _)]

end BerryTabor
