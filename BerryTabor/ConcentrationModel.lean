module

public import BerryTabor.ConcentrationBlocks
public import BerryTabor.RareModel
public import BerryTabor.Window

@[expose] public section


/-!
# Bounded differences for the Laplace statistic on a fixed energy interval

The origin is sampled uniformly in *physical energy*. In particular no random
density or coordinate change is used in the concentration bound. Replacing
one cube's vector changes only the factors in that cube. Each affected label
can influence the test only within one short interval at its old energy and
one at its new energy.
-/

open Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology

noncomputable section

namespace BerryTabor

variable {a b : ℝ}

/-- Identity unfolding with normalized Lebesgue measure on [a,b]. -/
def Band.physical (hab : a < b) : Band where
  lo := a
  hi := b
  lt := hab
  F := id
  mono := monotone_id
  ρ := fun _ => 1
  measurable := measurable_const
  μ := uniformBand a b
  prob := by
    constructor
    have hpos := sub_pos.mpr hab
    rw [uniformBand, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  uniform := Measure.map_id
  regular := ae_of_all _ fun e => ⟨zero_lt_one, hasDerivAt_id e⟩

lemma Band.physical_interval (hab : a < b) {u v : ℝ} (huv : u ≤ v) :
    (Band.physical hab).μ.real (Set.Icc u v) ≤ (b-a)⁻¹ * (v-u) := by
  have hpos := sub_pos.mpr hab
  have hlen := sub_nonneg.mpr huv
  have h : (Band.physical hab).μ (Set.Icc u v) ≤ ENNReal.ofReal ((b-a)⁻¹ * (v-u)) := by
    change uniformBand a b (Set.Icc u v) ≤ _
    rw [uniformBand, Measure.smul_apply, smul_eq_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ← Real.volume_Icc]
    exact mul_le_mul_right (Measure.restrict_le_self _) _
  simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ (b-a)⁻¹ * (v-u) by positivity)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

lemma Test.physical_cost (p : Test) (hab : a < b) {R ε : ℝ} (hε : 0 < ε)
    (hs : ∀ t, R < |t| → p.factor t = 1) (y e : ℝ) :
    |p.factor ((y-e)/ε) - 1| ≤ (Band.physical hab).cost R ε y e := by
  by_cases hv : |(y-e)/ε| ≤ R
  · rw [(Band.physical hab).cost_one (e := e) (y := y) hε hv]
    exact abs_sub_le_iff.mpr ⟨by linarith [(p.factor_mem ((y-e)/ε)).2],
      by linarith [(p.factor_mem ((y-e)/ε)).1]⟩
  · rw [hs _ (lt_of_not_ge hv), sub_self, abs_zero]
    exact (Band.physical hab).cost_nonneg _ _ _ _

lemma modelAverage_abs_le_one (B : Band) (p : Test) (s : Spectrum) (ε : ℝ) :
    |modelAverage B p s ε| ≤ 1 := by
  have h : ∀ᵐ e ∂B.μ, ‖modelTest B p s ε e‖ ≤ 1 := by
    refine ae_of_all _ fun e => ?_
    have ht := modelTest_mem B p s ε e
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  simpa only [modelAverage, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const h

namespace Rare.Model

variable (M : Model) (p : Test)

/-- Measurability in the whole vector of cube coefficients. -/
theorem measurable_modelAverage (B : Band) (ε : ℝ) :
    Measurable (fun ω => modelAverage B p (M.spectrum ω) ε) := by
  have hm : Measurable (fun z : (∀ q, M.U q) × ℝ =>
      modelTest B p (M.spectrum z.1) ε z.2) := by
    change Measurable (fun z : (∀ q, M.U q) × ℝ => ∏ i : Σ q, { i // i ∈ M.active q },
      p.factor ((M.level i.1 i.2.1 (z.1 i.1) - z.2) * B.ρ z.2 / ε))
    refine Finset.measurable_fun_prod _ fun i _ => p.factor_cont.measurable.comp ?_
    exact ((((M.measurable i.1 i.2.1).comp
      ((measurable_pi_apply i.1).comp measurable_fst)).sub measurable_snd).mul
      (B.measurable.comp measurable_snd)).div_const ε
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Only one cube contributes to the difference between the two products. -/
theorem one_cube_bound (B : Band) (ε e : ℝ) (q : M.Q) {x y : ∀ k, M.U k}
    (hxy : ∀ k, k ≠ q → x k = y k) :
    |modelTest B p (M.spectrum x) ε e - modelTest B p (M.spectrum y) ε e| ≤
      ∑ i ∈ M.active q,
        |p.factor ((M.level q i (x q) - e) * B.ρ e / ε) -
          p.factor ((M.level q i (y q) - e) * B.ρ e / ε)| := by
  let X := M.experiment B p ε
  rw [← M.prod_avoid_eq, ← M.prod_avoid_eq]
  refine (prod_distance univ _ _
    (fun k => avoid_unit X.g X.unit e k x)
    (fun k => avoid_unit X.g X.unit e k y)).trans ?_
  rw [sum_eq_single q]
  · rw [M.avoid_eq, M.avoid_eq]
    exact prod_distance _ _ _ (fun _ => p.factor_mem _) (fun _ => p.factor_mem _)
  · intro k _ hk
    rw [M.avoid_eq, M.avoid_eq, hxy k hk, sub_self, abs_zero]
  · simp

/-- The energy-average difference is at most twice the mass in the
potential windows of this cube's labels. -/
theorem physical_change (hab : a < b) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hs : ∀ t, R < |t| → p.factor t = 1) (q : M.Q) {x y : ∀ k, M.U k}
    (hxy : ∀ k, k ≠ q → x k = y k) :
    |modelAverage (Band.physical hab) p (M.spectrum x) ε -
      modelAverage (Band.physical hab) p (M.spectrum y) ε| ≤
      2 * (M.active q).card * ((Band.physical hab).rate R * ε) := by
  let B := Band.physical hab
  let L (w : ∀ k, M.U k) (i : M.I) := M.level q i (w q)
  let c (w : ∀ k, M.U k) (e : ℝ) := ∑ i ∈ M.active q, B.cost R ε (L w i) e
  have hc (w) : Integrable (c w) B.μ := B.sum_cost_integrable _ _ _ _
  have hi (w) : Integrable (modelTest B p (M.spectrum w) ε) B.μ :=
    Integrable.of_mem_Icc (0 : ℝ) 1 (modelTest_measurable _ _ _ _).aemeasurable
      (ae_of_all _ (modelTest_mem _ _ _ _))
  unfold modelAverage
  rw [← integral_sub (hi x) (hi y)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((hi x).sub (hi y)).abs
    ((hc x).add (hc y)) ?_).trans ?_)
  · intro e
    refine (M.one_cube_bound p B ε e q hxy).trans ?_
    change _ ≤ (∑ i ∈ M.active q, B.cost R ε (L x i) e) +
      (∑ i ∈ M.active q, B.cost R ε (L y i) e)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [B, Band.physical, mul_one]
    refine (abs_sub_le _ 1 _).trans (add_le_add (p.physical_cost hab hε hs _ _) ?_)
    rw [abs_sub_comm]
    exact p.physical_cost hab hε hs _ _
  · simp only [Pi.add_apply, integral_add (hc x) (hc y)]
    have hx := B.sum_cost_le (M.active q) (L x) hR hε.le
    have hy := B.sum_cost_le (M.active q) (L y) hR hε.le
    exact (add_le_add hx hy).trans (le_of_eq (by ring))


/-- The bounded-difference theorem applied to this concrete Laplace test. -/
theorem physical_concentration (hab : a < b) {R ε V t : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hs : ∀ u, R < |u| → p.factor u = 1)
    (hv : (∑ q : M.Q, (2 * (M.active q).card * ((Band.physical hab).rate R * ε))^2) ≤ V)
    (ht : 0 ≤ t) :
    Measure.pi M.law {ω |
      t ≤ |modelAverage (Band.physical hab) p (M.spectrum ω) ε -
        (M.experiment (Band.physical hab) p ε).mean (Band.physical hab).μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t^2 / V)) := by
  let B := Band.physical hab
  have hr := B.rate_nonneg hR
  let cost (q : M.Q) : ℝ≥0 := ⟨2 * (M.active q).card * (B.rate R * ε), by positivity⟩
  have hd : BoundedDifferences (fun ω => modelAverage B p (M.spectrum ω) ε) cost :=
    fun q _ _ hxy => M.physical_change p hab hR hε hs q hxy
  rw [M.mean_eq]
  exact mcdiarmid_pi M.law (M.measurable_modelAverage p B ε)
    (fun ω => modelAverage_abs_le_one _ _ _ _) hd hv ht

/-- At scale j, with at most C j^k cubes of site mass at most K/j^k, the
exponent is at least quadratic in j whenever k ≥ 2. -/
theorem physical_concentration_at_scale (hab : a < b) {R ε C K t : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hs : ∀ u, R < |u| → p.factor u = 1)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hn : (Fintype.card M.Q : ℝ) ≤ C * (j : ℝ)^k)
    (hm : ∀ q : M.Q, (M.active q).card * ε ≤ K / (j : ℝ)^k)
    (ht : 0 ≤ t) :
    Measure.pi M.law {ω |
      t ≤ |modelAverage (Band.physical hab) p (M.spectrum ω) ε -
        (M.experiment (Band.physical hab) p ε).mean (Band.physical hab).μ|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-(2 * t^2 / (C * (2 * (Band.physical hab).rate R * K)^2)) * (j : ℝ)^2)) := by
  let B := Band.physical hab
  have hr := B.rate_nonneg hR
  let cost (q : M.Q) : ℝ≥0 := ⟨2 * (M.active q).card * (B.rate R * ε), by positivity⟩
  have hcost (q : M.Q) : (cost q : ℝ) ≤ 2 * B.rate R * K / (j : ℝ)^k := by
    calc
      _ = 2 * B.rate R * ((M.active q).card * ε) := by change 2 * (M.active q).card * (B.rate R * ε) = _; ring
      _ ≤ 2 * B.rate R * (K / (j : ℝ)^k) :=
        mul_le_mul_of_nonneg_left (hm q) (by positivity)
      _ = _ := by ring
  have hsq := sum_sq_of_block_sizes hj hk hC hn hcost
  have he : -(2 * t^2 / (C * (2 * B.rate R * K)^2)) * (j : ℝ)^2 =
      -2 * t^2 / ((C * (2 * B.rate R * K)^2) / (j : ℝ)^2) := by
    rw [div_div_eq_mul_div]
    ring
  rw [he]
  exact M.physical_concentration p hab hR hε hs hsq ht

end Rare.Model

end BerryTabor
