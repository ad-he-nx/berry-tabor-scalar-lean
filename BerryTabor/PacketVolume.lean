module

public import BerryTabor.Packet

@[expose] public section


/-! # Phase volume of a decreasing family of collars -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b : ℝ} {S : ℝ → SpectralBand} {d : ℕ}


theorem PhaseWindow.collar (V : PhaseWindow μ H a b)
    (hf : ∃ t : ℝ, 0 < t ∧ μ (H ⁻¹' Icc (a-t) (b+t)) ≠ ⊤)
    {c : ℝ} (hc : μ.real (H ⁻¹' Icc a b) < c) :
    ∃ r : ℝ, 0 < r ∧ μ (H ⁻¹' Icc (a-r) (b+r)) ≠ ⊤ ∧
      μ.real (H ⁻¹' Icc (a-r) (b+r)) < c := by
  obtain ⟨t,ht,ht'⟩ := hf
  let r (n : ℕ) := t / ((n:ℝ)+1)
  let D (n : ℕ) := H ⁻¹' Icc (a-r n) (b+r n)
  have he : Antitone r := by
    intro m n h
    unfold r
    gcongr
  have hd : Antitone D := fun _ _ h => preimage_mono
    (Icc_subset_Icc (sub_le_sub_left (he h) _) (add_le_add_right (he h) _))
  have hz : μ (D 0) ≠ ⊤ := by simpa [D,r] using ht'
  have hl := tendsto_measure_iInter_atTop (μ := μ) (s := D)
    (fun _ => (V.measurable measurableSet_Icc).nullMeasurableSet) hd ⟨0,hz⟩
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_const_nhds (x := t) |>.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

  have hi : (⋂ n, D n) = H ⁻¹' Icc a b := by
    ext x
    rw [mem_iInter]
    change (∀ n, H x ∈ Icc (a-r n) (b+r n)) ↔ H x ∈ Icc a b
    constructor
    · intro h
      constructor
      · simpa only [sub_zero] using le_of_tendsto
          (tendsto_const_nhds.sub hr) (.of_forall fun i => (h i).1)
      · simpa only [add_zero] using ge_of_tendsto
          (tendsto_const_nhds.add hr) (.of_forall fun i => (h i).2)
    intro h n
    have hu : 0 ≤ r n := by unfold r; positivity
    exact ⟨(sub_le_self _ hu).trans h.1,h.2.trans (le_add_of_nonneg_right hu)⟩
  rw [hi] at hl
  obtain ⟨n,hn⟩ := ((ENNReal.tendsto_toReal V.finite |>.comp hl).eventually
    (gt_mem_nhds hc)).exists
  exact ⟨r n,by unfold r; positivity,measure_ne_top_of_subset (hd (Nat.zero_le n)) hz,hn⟩

end BerryTabor
