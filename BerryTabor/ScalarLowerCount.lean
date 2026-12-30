module

public import BerryTabor.DivisionGapTail

@[expose] public section


/-! # The Poisson empty-window law forces a Weyl lower bound -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Topology Set Filter
open scoped ENNReal Classical
variable {d : ℕ} {u v c : ℝ} {F : ℝ → ℝ} {Z : ℝ → Spectrum}

theorem length_le_card (s : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) :
    length s r ≤ s.card * r := by
  refine (measureReal_biUnion_finset_le s (μ := volume) (fun x => Ioc (x-r) x)).trans ?_
  simp [Real.volume_real_Ioc_of_le (sub_le_self _ hr)]

theorem length_le_size (Z : Spectrum) (F : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    length (values Z F) r ≤ Z.size * r := by
  have hc : (values Z F).card ≤ Fintype.card Z.Label :=
    Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  exact (length_le_card _ hr).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hr)

theorem short_test (hu : u < v) (hc : c < v-u) :
    ∃ t : ℝ, 0 < t ∧ c*t < (v-u)*(1-Real.exp (-t)) := by
  have ht : Tendsto (fun t : ℝ => c*(t+1)) (𝓝[>] 0) (𝓝 c) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hh.add_const 1).const_mul c
  obtain ⟨t,hc',ht'⟩ := ((ht.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  refine ⟨t,ht',?_⟩
  have he : t/(t+1) ≤ 1 - Real.exp (-t) := by
    rw [Real.exp_neg,le_sub_comm,← one_div]
    refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp t)).trans ?_
    exact le_of_eq (by field_simp; ring)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu.le))
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  convert! mul_lt_mul_of_pos_right hc' ht' using 1
  ring

theorem lower_count (hu : u < v)
    (hlen : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun h : ℝ => length (values (Z h) F) (h^d*t))
        (𝓝[>] 0) (𝓝 ((v-u)*(1-Real.exp (-t))))) (hc : c < v-u) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, c < h^d * (Z h).size := by
  obtain ⟨t,ht,hc'⟩ := short_test hu hc
  filter_upwards [(hlen t ht.le).eventually (lt_mem_nhds hc'),self_mem_nhdsWithin]
    with h hh (hp : 0 < h)
  apply lt_of_mul_lt_mul_right _ ht.le
  rw [mul_comm (h^d),mul_assoc]
  exact hh.trans_le (length_le_size _ _ (by positivity))

end BerryTabor.Gap
