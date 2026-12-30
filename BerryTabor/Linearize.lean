module

public import BerryTabor.Window

@[expose] public section


/-!
# Unfolding near almost every physical origin

The first estimate is uniform over all levels, even though its threshold
can depend on the origin. The threshold disappears by dominated convergence.
-/

noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

/-- Uniform Taylor bound on a shrinking window. -/
theorem local_linearity {F : ℝ → ℝ} {e r C t : ℝ} (hd : HasDerivAt F r e)
    (hC : 0 < C) (ht : 0 < t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y : ℝ, |y-e| ≤ C * ε →
      |(F y - F e) / ε - (y-e)*r / ε| ≤ t := by
  have h := hd.isLittleO.bound (show 0 < t / C by positivity)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < δ / C by positivity))] with ε hε hsmall
  change 0 < ε at hε
  change ε < δ / C at hsmall
  intro y hy
  have hh := hb (y := y) (by
    rw [Real.dist_eq]
    exact hy.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hC).mp hsmall)))
  simp only [Real.norm_eq_abs, smul_eq_mul] at hh
  rw [← sub_div, abs_div, abs_of_pos hε, div_le_iff₀ hε]
  calc
    _ ≤ t / C * |y-e| := hh
    _ ≤ t / C * (C * ε) := by gcongr
    _ = t * ε := by field_simp

/-- Monotonicity excludes all distant levels for the exact and linear tests. -/
lemma offset_alternative {F : ℝ → ℝ} {e r R η C ε : ℝ}
    (hm : Monotone F) (hr : 0 < r) (hε : 0 < ε)
    (hC : 0 < C) (hCR : C*r = R+2) (hη : η ≤ 1/2)
    (hl : ∀ y : ℝ, |y-e| ≤ C*ε → |(F y - F e)/ε - (y-e)*r/ε| ≤ η)
    (y : ℝ) :
    |(F y - F e)/ε - (y-e)*r/ε| ≤ η ∨
      (R + 1 < |(F y - F e)/ε| ∧ R + 1 < |(y-e)*r/ε|) := by
  by_cases h : |y-e| ≤ C*ε
  · exact Or.inl (hl y h)
  right
  have hc : 0 ≤ C * ε := by positivity
  rcases lt_abs.mp (lt_of_not_ge h) with hp | hn
  · have hb := (abs_le.mp (hl (e + C*ε) (by
      simp only [add_sub_cancel_left, abs_of_nonneg hc, le_refl]))).1
    have he : (e + C*ε - e)*r/ε = C*r := by field_simp; ring
    rw [he, hCR] at hb
    have h1 := div_le_div_of_nonneg_right
      (sub_le_sub_right (hm (show e + C*ε ≤ y by linarith)) (F e)) hε.le
    have h2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show e + C*ε - e ≤ y - e by linarith) hr.le) hε.le
    rw [he, hCR] at h2
    exact ⟨lt_abs.mpr (Or.inl (by linarith)), lt_abs.mpr (Or.inl (by linarith))⟩
  · have hb := (abs_le.mp (hl (e - C*ε) (by
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hc]))).2
    have he : (e - C*ε - e)*r/ε = -(C*r) := by field_simp; ring
    rw [he, hCR] at hb
    have h1 := div_le_div_of_nonneg_right
      (sub_le_sub_right (hm (show y ≤ e - C*ε by linarith)) (F e)) hε.le
    have h2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show y - e ≤ e - C*ε - e by linarith) hr.le) hε.le
    rw [he, hCR] at h2
    exact ⟨lt_abs.mpr (Or.inr (by linarith)), lt_abs.mpr (Or.inr (by linarith))⟩

lemma scale_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun h : ℝ => h ^ d) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa [zero_pow hd.ne'] using
    (show Tendsto (fun h : ℝ => h^d) (𝓝[>] 0) (𝓝 ((0 : ℝ)^d)) from (tendsto_id.mono_left nhdsWithin_le_nhds).pow d),
    eventually_mem_nhdsWithin.mono fun h hh => pow_pos (show 0 < h from hh) _⟩


/-- For every error tolerance, the exact and linear tests agree up to that
tolerance, charged only to the window of the actual label. This covers the
case x = y, hence also the cost of deleting one model label. -/
theorem Band.linearization (B : Band) (p : Test) {d : ℕ} (hd : 0 < d)
    {R t : ℝ} (hR : 0 < R) (hout : ∀ z, R < |z| → p.factor z = 1) (ht : 0 < t) :
    ∀ᵐ e ∂B.μ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x y : ℝ, |x-y| ≤ h^(d+1) →
        |p.factor ((x-e)*B.ρ e / h^d) - p.factor ((B.F y-B.F e) / h^d)| ≤
        t * B.cost (R+1) (h^d) y e ∧
        |p.factor ((x-e)*B.ρ e / h^d) - 1| ≤ B.cost (R+1) (h^d) y e := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp p.factor_uniform t ht
  let η := min (δ/3) (1/2)
  have heta : 0 < η := by unfold η; positivity
  have he1 : η ≤ 1/2 := min_le_right _ _
  have heδ : 2*η < δ := by have : η ≤ δ/3 := min_le_left _ _; linarith
  filter_upwards [B.regular] with e he
  obtain ⟨hr, hder⟩ := he
  let C := (R+2) / B.ρ e
  have hC : 0 < C := by unfold C; positivity
  have hCR : C * B.ρ e = R+2 := div_mul_cancel₀ _ hr.ne'
  filter_upwards [(scale_limit hd).eventually (local_linearity hder hC heta),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < η / B.ρ e by positivity))] with h hl hpos hsmall
  change 0 < h at hpos
  change h < η / B.ρ e at hsmall
  have hp := pow_pos hpos d
  intro x y hxy
  let a := (x-e) * B.ρ e / h^d
  let b := (y-e) * B.ρ e / h^d
  let z := (B.F y - B.F e) / h^d
  have hab : |a - b| ≤ η := by
    unfold a b
    rw [← sub_div, ← sub_mul, sub_sub_sub_cancel_right,
      abs_div, abs_of_pos hp, abs_mul, abs_of_pos hr, div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hxy hr.le).trans (by
      rw [pow_succ, mul_assoc, mul_comm η]
      exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ hr).mp hsmall).le hp.le)
  have hz : |z| ≤ R+1 → |a-z| < δ := by
    intro hz
    rcases offset_alternative B.mono hr hp hC hCR he1 hl y with hzb | hfar
    · have hba : |b-z| ≤ η := (abs_sub_comm b z).trans_le hzb
      exact lt_of_le_of_lt (abs_sub_le a b z) (by linarith)
    · exact (hz.not_gt hfar.1).elim
  by_cases hv : |z| ≤ R+1
  · rw [B.cost_one hp hv, mul_one]
    have hclose := hu (a := a) (b := z) (by rw [Real.dist_eq]; exact hz hv)
    rw [Real.dist_eq] at hclose
    exact ⟨hclose.le, abs_le.mpr ⟨by linarith [(p.factor_mem a).1],
      by linarith [(p.factor_mem a).2]⟩⟩
  have ha : R < |a| := by
    have hb : R+1/2 < |b| := by
      rcases offset_alternative B.mono hr hp hC hCR he1 hl y with hzb | hfar
      · change |z-b| ≤ η at hzb
        linarith [show |z| ≤ |z-b| + |b| by simpa using abs_sub_le z b 0]
      · have : R+1 < |b| := hfar.2
        linarith
    linarith [show |b| ≤ |b-a| + |a| by simpa using abs_sub_le b a 0, abs_sub_comm a b]
  rw [hout _ ha, hout z (by linarith), sub_self, abs_zero]
  have hc := B.cost_nonneg (R+1) (h^d) y e
  exact ⟨mul_nonneg ht.le hc, hc⟩

end BerryTabor
