module

public import BerryTabor.Coupling

@[expose] public section


/-! # A comparison uniform in the coupling, at each regular origin -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

theorem Band.comparison (B : Band) (p : Test) {d : ℕ} (hd : 0 < d)
    {R t : ℝ} (hR : 0 < R) (hout : ∀ z, R < |z| → p.factor z = 1) (ht : 0 < t) :
    ∀ᵐ e ∂B.μ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ X Y : Spectrum, ∀ m : Coupling X Y,
      m.Close (h^(d+1)) →
      |modelTest B p X (h^d) e - unfoldedTest p Y B.F (h^d) (B.F e)| ≤
        m.charge B (R+1) t (h^d) e := by
  filter_upwards [B.linearization p hd hR hout ht] with e hlin
  filter_upwards [hlin, self_mem_nhdsWithin] with h hh hpos
  change 0 < h at hpos
  intro X Y m hm
  let a := fun i => p.factor ((X.level i - e)*B.ρ e / h^d)
  let b := fun i => p.factor ((B.F (Y.level i)-B.F e)/h^d)
  let x := ∏ j, a (m.left j)
  let y := ∏ j, b (m.right j)
  have ha : ∀ i, a i ∈ Icc (0 : ℝ) 1 := fun _ => p.factor_mem _
  have hb : ∀ i, b i ∈ Icc (0 : ℝ) 1 := fun _ => p.factor_mem _
  have hx : |(∏ i, a i) - x| ≤
      ∑ i ∈ unused m.left, B.cost (R+1) (h^d) (X.level i) e := by
    refine (prod_delete m.left a ha).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (hh (X.level i) (X.level i) (by rw [sub_self, abs_zero]; positivity)).2
  have hy : |(∏ i, b i) - y| ≤
      ∑ i ∈ unused m.right, B.cost (R+1) (h^d) (Y.level i) e := by
    refine (prod_delete m.right b hb).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hz : |(B.F (Y.level i)-B.F e)/h^d| ≤ R
    · rw [B.cost_one (pow_pos hpos d) (show |(B.F (Y.level i)-B.F e)/h^d| ≤ R+1 by linarith)]
      exact abs_le.mpr ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩
    · simp only [b, hout _ (lt_of_not_ge hz), sub_self, abs_zero]
      exact B.cost_nonneg _ _ _ _
  have hxy : |x - y| ≤
      t * ∑ j : m.J, B.cost (R+1) (h^d) (Y.level (m.right j)) e := by
    rw [Finset.mul_sum]
    exact (Rare.prod_distance _ (fun j => a (m.left j)) (fun j => b (m.right j))
      (fun _ => ha _) (fun _ => hb _)).trans
        (Finset.sum_le_sum fun j _ => (hh _ _ (hm j)).1)
  change |(∏ i, a i) - ∏ i, b i| ≤ _
  unfold Coupling.charge
  linarith only [hx, hy, hxy, abs_sub_le (∏ i, a i) x (∏ i, b i),
    abs_sub_le x y (∏ i, b i), abs_sub_comm y (∏ i, b i)]

/-- A nonnegative excess which vanishes eventually at almost every point
has negligible integral if it is dominated by a unit-size test error. -/
theorem integral_excess {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : ℝ → α → ℝ} (hf : ∀ h, Integrable (f h) μ) (hg : ∀ h, Integrable (g h) μ)
    (hu : ∀ h x, |f h x| ≤ 1) (hp : ∀ h x, 0 ≤ g h x)
    (ha : ∀ᵐ x ∂μ, ∀ᶠ h in 𝓝[>] (0 : ℝ), |f h x| ≤ g h x) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |∫ x, f h x ∂μ| ≤ (∫ x, g h x ∂μ) + δ := by
  let z := fun h x => max (|f h x| - g h x) 0
  have zi : ∀ h, Integrable (z h) μ := fun h =>
    ((hf h).abs.sub (hg h)).sup (integrable_const 0)
  have hz : Tendsto (fun h => ∫ x, z h x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hu' : ∀ h x, ‖z h x‖ ≤ (1 : ℝ) := by
      intro h x
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ z h x from le_max_right _ _)]
      exact max_le ((sub_le_self _ (hp h x)).trans (hu h x)) zero_le_one
    have hl : ∀ᵐ x ∂μ, Tendsto (fun h => z h x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      filter_upwards [ha] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with h hh
      exact (max_eq_right (sub_nonpos.mpr hh)).symm
    simpa using tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (F := z) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (.of_forall fun h => (zi h).aestronglyMeasurable)
      (.of_forall fun h => .of_forall (hu' h)) (integrable_const _) hl
  intro δ hδ
  filter_upwards [hz.eventually (gt_mem_nhds hδ)] with h hh
  have he : |∫ x, f h x ∂μ| ≤ ∫ x, |f h x| ∂μ := abs_integral_le_integral_abs
  apply he.trans
  calc
    _ ≤ ∫ x, g h x + z h x ∂μ := integral_mono (hf h).abs ((hg h).add (zi h))
      (fun x => by dsimp [z]; linarith [le_max_left (|f h x| - g h x) (0 : ℝ)])
    _ ≤ _ := by rw [integral_add (hg h) (zi h)]; exact add_le_add le_rfl (le_of_lt hh)

end BerryTabor
