module

public import BerryTabor.ConcentrationMesh
public import BerryTabor.ConcentrationModel
public import BerryTabor.Transfer

@[expose] public section


/-!
# Interpolation between a continuum parameter and its mesh point

Both the energy levels and the normalization change. A uniform continuity
estimate controls the matched factors. Labels entering or leaving the fixed
rectangle are counted separately via the coupling defect.
-/

open Filter MeasureTheory Finset
open scoped Topology

noncomputable section

namespace BerryTabor

variable {a b R ε ε' δ t : ℝ}

/-- If one normalized offset is visible, the difference between the two
offsets can be controlled without any bound on the absolute energy. -/
theorem offset_difference {x y e : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hxy : |x - y| ≤ δ * ε') (hs : |ε' - ε| ≤ δ * ε')
    (hv : |(x-e)/ε| ≤ R) :
    |(x-e)/ε - (y-e)/ε'| ≤ δ * (1+R) := by
  let u := (x-e)/ε
  have he : (x-e)/ε - (y-e)/ε' = ((x-y) + u*(ε'-ε))/ε' := by
    unfold u
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hε', div_le_iff₀ hε']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hR : 0 ≤ R := (abs_nonneg _).trans hv
  exact (add_le_add hxy (mul_le_mul hv hs (abs_nonneg _) hR)).trans_eq (by ring)

/-- A convenient modulus for a compactly supported test. -/
theorem Test.interpolation_modulus (p : Test) (hR : 0 < R) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u v, |u - v| ≤ δ * (1+R) → |p.factor u - p.factor v| ≤ t := by
  obtain ⟨r, hr, hc⟩ := Metric.uniformContinuous_iff.mp p.factor_uniform t ht
  have hpos : 0 < 1+R := by linarith
  refine ⟨min 1 (r / 2 / (1+R)), by positivity, min_le_left _ _, ?_⟩
  intro u v huv
  have hlt : |u-v| < r := by
    refine huv.trans_lt ?_
    have h := (le_div_iff₀ hpos).mp (min_le_right (1 : ℝ) (r / 2 / (1+R)))
    exact h.trans_lt (half_lt_self hr)
  rw [← Real.dist_eq]
  exact (hc (by rwa [Real.dist_eq])).le

private theorem physical_delete (hab : a < b) (p : Test) (hε : 0 < ε)
    (hε' : ε ≤ ε') (hout : ∀ u, R < |u| → p.factor u = 1) (x e : ℝ) :
    |p.factor ((x-e)/ε) - 1| ≤ (Band.physical hab).cost (R+1) ε' x e := by
  by_cases hv : |(x-e)/ε| ≤ R
  · have hεp := hε.trans_le hε'
    have h : |(x-e)/ε'| ≤ R+1 := by
      rw [abs_div, abs_of_pos hε] at hv
      rw [abs_div, abs_of_pos hεp]
      exact ((div_le_div_of_nonneg_left (abs_nonneg _) hε hε').trans hv).trans (by linarith)
    rw [(Band.physical hab).cost_one (e := e) (y := x) hεp h]
    exact abs_sub_le_iff.mpr ⟨by linarith [(p.factor_mem ((x-e)/ε)).2],
      by linarith [(p.factor_mem ((x-e)/ε)).1]⟩
  · rw [hout _ (lt_of_not_ge hv), sub_self, abs_zero]
    exact (Band.physical hab).cost_nonneg _ _ _ _

private theorem physical_match (hab : a < b) (p : Test) (hε : 0 < ε)
    (hε' : ε ≤ ε') (hR : 0 < R) (hout : ∀ u, R < |u| → p.factor u = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    (hc : ∀ u v, |u - v| ≤ δ * (1+R) → |p.factor u - p.factor v| ≤ t)
    (hrel : ε' - ε ≤ δ * ε) {x y : ℝ} (hxy : |x - y| ≤ δ * ε) (e : ℝ) :
    |p.factor ((x-e)/ε) - p.factor ((y-e)/ε')| ≤
      t * (Band.physical hab).cost (R+1) ε' y e := by
  have hεp := hε.trans_le hε'
  have hrel' : |ε' - ε| ≤ δ * ε := by rwa [abs_of_nonneg (sub_nonneg.mpr hε')]
  by_cases hy : |(y-e)/ε'| ≤ R
  · have h' : |(y-e)/ε'| ≤ R+1 := by linarith
    rw [(Band.physical hab).cost_one (e := e) (y := y) hεp h', mul_one, abs_sub_comm]
    exact hc _ _ (offset_difference hεp hε (by rwa [abs_sub_comm])
      (by rwa [abs_sub_comm]) hy)
  by_cases hx : |(x-e)/ε| ≤ R
  · have h' : |(y-e)/ε'| ≤ R+1 := by
      have hyx : |y-x| ≤ ε := by
        rw [abs_sub_comm]
        exact hxy.trans (mul_le_of_le_one_left hε.le hδ1)
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε] at hx
      rw [abs_div, abs_of_pos hεp, div_le_iff₀ hεp]
      exact (abs_sub_le y x e).trans ((add_le_add hyx hx).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hε' hR.le]))
    rw [(Band.physical hab).cost_one (e := e) (y := y) hεp h', mul_one]
    have hmul := mul_le_mul_of_nonneg_left hε' hδ.le
    exact hc _ _ (offset_difference hε hεp (hxy.trans hmul) (hrel'.trans hmul) hx)
  rw [hout _ (lt_of_not_ge hx), hout _ (lt_of_not_ge hy), sub_self, abs_zero]
  exact mul_nonneg ht.le ((Band.physical hab).cost_nonneg _ _ _ _)

/-- Comparison with a coarser scale. All constants are uniform in the
spectra and the origin. -/
theorem Coupling.physical_comparison {X Y : Spectrum} (m : Coupling X Y)
    (hab : a < b) (p : Test) (hε : 0 < ε) (hε' : ε ≤ ε')
    (hR : 0 < R) (hout : ∀ u, R < |u| → p.factor u = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    (hc : ∀ u v, |u - v| ≤ δ * (1+R) → |p.factor u - p.factor v| ≤ t)
    (hrel : ε' - ε ≤ δ * ε) (hxy : m.Close (δ * ε)) (e : ℝ) :
    |modelTest (Band.physical hab) p X ε e - modelTest (Band.physical hab) p Y ε' e| ≤
      m.charge (Band.physical hab) (R+1) t ε' e := by
  let B := Band.physical hab
  let f := fun i => p.factor ((X.level i - e)/ε)
  let g := fun i => p.factor ((Y.level i - e)/ε')
  let u := ∏ j, f (m.left j)
  let v := ∏ j, g (m.right j)
  have hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1 := fun _ => p.factor_mem _
  have hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1 := fun _ => p.factor_mem _
  have hx : |(∏ i, f i) - u| ≤
      ∑ i ∈ unused m.left, B.cost (R+1) ε' (X.level i) e :=
    (prod_delete m.left f hf).trans (sum_le_sum fun i _ =>
      physical_delete hab p hε hε' hout (X.level i) e)
  have hy : |(∏ i, g i) - v| ≤
      ∑ i ∈ unused m.right, B.cost (R+1) ε' (Y.level i) e :=
    (prod_delete m.right g hg).trans (sum_le_sum fun i _ =>
      physical_delete hab p (hε.trans_le hε') le_rfl hout (Y.level i) e)
  have hm : |u-v| ≤ t * ∑ j : m.J, B.cost (R+1) ε' (Y.level (m.right j)) e := by
    rw [Finset.mul_sum]
    exact (Rare.prod_distance _ (fun j => f (m.left j)) (fun j => g (m.right j))
      (fun _ => hf _) (fun _ => hg _)).trans (sum_le_sum fun j _ =>
        physical_match hab p hε hε' hR hout hδ hδ1 ht hc hrel (hxy j) e)
  have h : |(∏ i, f i) - ∏ i, g i| ≤ m.charge B (R+1) t ε' e := by
    unfold charge
    linarith only [hx, hy, hm, abs_sub_le (∏ i, f i) u (∏ i, g i),
      abs_sub_le u v (∏ i, g i), abs_sub_comm v (∏ i, g i)]
  simpa only [modelTest, f, g, B, Band.physical, mul_one] using h

/-- Integrated comparison. Unmatched mass and the modulus of continuity
enter additively. -/
theorem Coupling.physical_average {X Y : Spectrum} (m : Coupling X Y)
    (hab : a < b) (p : Test) (hε : 0 < ε) (hε' : ε ≤ ε')
    (hR : 0 < R) (hout : ∀ u, R < |u| → p.factor u = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    (hc : ∀ u v, |u - v| ≤ δ * (1+R) → |p.factor u - p.factor v| ≤ t)
    (hrel : ε' - ε ≤ δ * ε) (hxy : m.Close (δ * ε)) :
    |modelAverage (Band.physical hab) p X ε - modelAverage (Band.physical hab) p Y ε'| ≤
      (Band.physical hab).rate (R+1) * (ε' * m.defect + t * (ε' * m.size)) := by
  let B := Band.physical hab
  have hx := model_integrable B p X ε
  have hy := model_integrable B p Y ε'
  rw [modelAverage, modelAverage, ← integral_sub hx hy]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hx.sub hy).abs
    (m.charge_integrable B (R+1) t ε') ?_).trans
      (m.integral_charge B (by linarith) ht.le (hε.trans_le hε').le))
  exact m.physical_comparison hab p hε hε' hR hout hδ hδ1 ht hc hrel hxy

/-- A form ready for mesh interpolation, with tolerance chosen before the
spectra, their number of matched labels and the two windows. -/
theorem physical_average_uniform (hab : a < b) (p : Test) {M : ℝ} (hM : 0 ≤ M) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (X Y : Spectrum) (m : Coupling X Y) (ε ε' : ℝ),
        0 < ε → ε ≤ ε' → ε' - ε ≤ δ * ε → m.Close (δ * ε) →
        ε' * m.defect ≤ δ → ε' * m.size ≤ M →
        |modelAverage (Band.physical hab) p X ε - modelAverage (Band.physical hab) p Y ε'| ≤ t := by
  obtain ⟨R, hR, hout⟩ := p.exists_radius
  let r := (Band.physical hab).rate (R+1)
  have hr : 0 ≤ r := (Band.physical hab).rate_nonneg (by linarith)
  let η := t / (r * (1+M) + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨s, hs, hs1, hc⟩ := p.interpolation_modulus hR hη
  refine ⟨min η s, by positivity, ?_⟩
  intro X Y m ε ε' hε hε' hrel hxy hd hm
  have hmin := mul_le_mul_of_nonneg_right (min_le_right η s) hε.le
  have h := m.physical_average hab p hε hε' hR hout hs hs1 hη hc (hrel.trans hmin)
    (fun j => (hxy j).trans hmin)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hd.trans (min_le_left _ _))
    (mul_le_mul_of_nonneg_left hm hη.le)) hr).trans ?_)
  have he : η * (r * (1+M) + 1) = t := div_mul_cancel₀ _ (by positivity)
  linarith only [he, hη]


/-- The window normalization changes by a vanishing relative amount on
the selected dyadic mesh. -/
theorem meshPoint_relative (d : ℕ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h^d ≤ (meshPoint d h)^d ∧
      (meshPoint d h)^d - h^d ≤ δ * h^d := by
  let g : ℝ → ℝ := fun h => 1 + (2 : ℝ)^(d+2)*h^(d+1)
  have hc : Continuous (fun h => (g h)^d) := by unfold g; fun_prop
  have ht : Tendsto (fun h => (g h)^d) (𝓝[>] 0) (𝓝 1) := by
    have hg : (g 0)^d = 1 := by simp [g]
    exact hg ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [meshPoint_error d, self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds (show (1 : ℝ) < 1+δ by linarith))] with h hh h₀ hlim
  change 0 < h at h₀
  change (g h)^d < 1+δ at hlim
  have hpt : meshPoint d h ≤ g h * h := by
    have h' := hh.2
    rw [mul_pow, pow_succ h (d+1)] at h'
    unfold g
    linarith only [h']
  refine ⟨pow_le_pow_left₀ h₀.le hh.1 d, ?_⟩
  have hh' := pow_le_pow_left₀ (h₀.le.trans hh.1) hpt d
  rw [mul_pow] at hh'
  linarith only [hh', mul_le_mul_of_nonneg_right hlim.le (pow_nonneg h₀.le d)]

/-- A coupling from the full model at h to the mesh model, with the
required error on each matched level and a vanishing discarded mass.
The mesh spectrum can already have discarded its non-core labels. -/
def MeshCoupled (d : ℕ) (X Y : ℝ → Spectrum) : Prop :=
  ∃ (M K : ℝ), 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ m : Coupling (X h) (Y (meshPoint d h)),
      m.Close (K * h^(d+1)) ∧ (meshPoint d h)^d * m.defect ≤ η ∧
      (meshPoint d h)^d * m.size ≤ M

theorem MeshCoupled.tendsto {d : ℕ} {X Y : ℝ → Spectrum} (hm : MeshCoupled d X Y)
    (hab : a < b) (p : Test) :
    Tendsto (fun h => modelAverage (Band.physical hab) p (X h) (h^d) -
      modelAverage (Band.physical hab) p (Y (meshPoint d h)) ((meshPoint d h)^d))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, K, hM, hcouple⟩ := hm
  refine Metric.tendsto_nhds.mpr fun t ht => ?_
  obtain ⟨δ, hδ, hcomp⟩ := physical_average_uniform hab p hM (half_pos ht)
  have hK : Tendsto (fun h : ℝ => K*h) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_const.mul continuous_id' : Continuous (fun h : ℝ => K*h)).tendsto 0
      |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  filter_upwards [hcouple δ hδ, meshPoint_relative d hδ, hK.eventually (gt_mem_nhds hδ),
    self_mem_nhdsWithin] with h hh hr hk h₀
  change 0 < h at h₀
  change K*h < δ at hk
  obtain ⟨m, hm, hd, hn⟩ := hh
  have hclose : m.Close (δ * h^d) := by
    intro i
    refine (hm i).trans ?_
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hk.le (pow_nonneg h₀.le d)]
  rw [Real.dist_eq, sub_zero]
  exact (hcomp _ _ m _ _ (pow_pos h₀ d) hr.1 hr.2 hclose hd hn).trans_lt (half_lt_self ht)

end BerryTabor
