module

public import BerryTabor.Transfer
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section


/-! # Countably many tests suffice, simultaneously for all h -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

/-- Select countably many parameters dense in the image. No topology
on the space of parameters is needed. -/
theorem countable_approximants {A E : Type*} [MetricSpace E] [SecondCountableTopology E]
    (g : A → E) : ∃ T : Set A, T.Countable ∧ ∀ x : A, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ T, dist (g x) (g y) < δ := by
  obtain ⟨S, hS, hsub, hc⟩ := exists_countable_dense_subset (range g)
  have he : ∀ s : S, ∃ a : A, g a = s.val := fun s => hsub s.property
  choose r hr using he
  let : Countable S := hS.to_subtype
  refine ⟨range r, countable_range r, fun x δ hδ => ?_⟩
  obtain ⟨y, hy, hx⟩ := Metric.mem_closure_iff.mp (hc (mem_range_self x)) δ hδ
  refine ⟨r ⟨y, hy⟩, mem_range_self _, ?_⟩
  rwa [hr]

namespace Test

def Supported (p : Test) (n : ℕ) : Prop := ∀ t, (n : ℝ) < |t| → p.factor t = 1

def restrictFactor (n : ℕ) (p : Test) : C(↥(Icc (-(n : ℝ)) n), ℝ) :=
  ⟨fun x => p.factor x, p.factor_cont.comp continuous_subtype_val⟩

theorem countable_supported (n : ℕ) :
    ∃ T : Set Test, T.Countable ∧ ∀ p : Test, p.Supported n → ∀ δ : ℝ, 0 < δ →
      ∃ q ∈ T, q.Supported n ∧ ∀ x, |p.factor x - q.factor x| ≤ δ := by
  obtain ⟨T, ht, H⟩ := countable_approximants
    (fun p : {p : Test // p.Supported n} => restrictFactor n p.val)
  refine ⟨Subtype.val '' T, ht.image _, fun p hp δ hδ => ?_⟩
  obtain ⟨q, hq, ha⟩ := H ⟨p,hp⟩ δ hδ
  refine ⟨q.val, mem_image_of_mem _ hq, q.property, fun x => ?_⟩
  by_cases hx : |x| ≤ n
  · have hh := (ContinuousMap.dist_lt_iff hδ).mp ha ⟨x, abs_le.mp hx⟩
    rw [Real.dist_eq] at hh
    exact hh.le
  · rw [hp x (lt_of_not_ge hx), q.property x (lt_of_not_ge hx), sub_self, abs_zero]
    exact hδ.le

lemma mass_dist {p q : Test} {n : ℕ} (hp : p.Supported n) (hq : q.Supported n)
    {δ : ℝ} (h : ∀ x, |p.factor x - q.factor x| ≤ δ) :
    |p.mass - q.mass| ≤ 2 * n * δ := by
  unfold mass
  rw [← integral_sub p.integrable_mass q.integrable_mass]
  let S := Icc (-(n : ℝ)) n
  have hs : MeasurableSet S := measurableSet_Icc
  have hi : Integrable (S.indicator (fun _ => δ)) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const (by simp [S]))
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ t : ℝ, S.indicator (fun _ => δ) t := by
      refine integral_mono (p.integrable_mass.sub q.integrable_mass).abs hi fun t => ?_
      dsimp
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht, sub_sub_sub_cancel_left, abs_sub_comm]
        exact h t
      · have ht' : (n : ℝ) < |t| := lt_of_not_ge (fun hh => ht (abs_le.mp hh))
        rw [indicator_of_notMem ht, hp _ ht', hq _ ht', sub_self, abs_zero]
    _ = _ := by
      unfold S
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le]
      · ring
      · linarith [(Nat.cast_nonneg (α := ℝ) n)]

lemma poisson_dist {p q : Test} {n : ℕ} (hp : p.Supported n) (hq : q.Supported n)
    {δ : ℝ} (h : ∀ x, |p.factor x - q.factor x| ≤ δ) :
    |p.poisson - q.poisson| ≤ 2 * n * δ :=
  (Rare.exp_neg_distance p.mass_nonneg q.mass_nonneg).trans (mass_dist hp hq h)

end Test

theorem unfolded_dist (B : Band) (Y : Spectrum) {p q : Test} {n : ℕ}
    (hp : p.Supported n) (hq : q.Supported n)
    {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 < ε)
    (h : ∀ x, |p.factor x - q.factor x| ≤ δ) :
    |unfoldedAverage B p Y ε - unfoldedAverage B q Y ε| ≤
      B.rate n * (ε * Y.size) * δ := by
  rw [unfoldedAverage_eq, unfoldedAverage_eq, ← integral_sub
    (unfolded_integrable _ _ _ _) (unfolded_integrable _ _ _ _)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ e, δ * ∑ i, B.cost n ε (Y.level i) e ∂B.μ := by
      refine integral_mono ((unfolded_integrable _ _ _ _).sub
        (unfolded_integrable _ _ _ _)).abs
        ((B.sum_cost_integrable _ _ _ _).const_mul _) (fun e => ?_)
      let z := fun i => (B.F (Y.level i) - B.F e) / ε
      rw [Finset.mul_sum]
      apply (Rare.prod_distance _ (fun i => p.factor (z i)) (fun i => q.factor (z i))
        (fun _ => p.factor_mem _) (fun _ => q.factor_mem _)).trans
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hz : |z i| ≤ n
      · rw [B.cost_one he hz, mul_one]
        exact h _
      · rw [hp _ (lt_of_not_ge hz), hq _ (lt_of_not_ge hz), sub_self, abs_zero]
        exact mul_nonneg hd (B.cost_nonneg _ _ _ _)
    _ ≤ _ := by
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (B.sum_cost_le _ _ (by positivity) he.le) hd).trans
      rw [Finset.card_univ, Spectrum.size]
      exact le_of_eq (by ring)

/-- There is one fixed countable family of determining functions for all
spectra obeying the volume bound, independently of the Hamiltonian. -/
theorem countable_determining :
    ∃ T : Set Test, T.Countable ∧ ∀ (B : Band) (d : ℕ) (Y : ℝ → Spectrum),
      BoundedMass d Y →
      (∀ p ∈ T, Tendsto (fun h => unfoldedAverage B p (Y h) (h^d))
        (𝓝[>] (0 : ℝ)) (𝓝 p.poisson)) → PoissonLimit B d Y := by
  choose T hT happrox using Test.countable_supported
  refine ⟨⋃ n, T n, countable_iUnion hT, ?_⟩
  intro B d Y hy h p
  obtain ⟨M, hM, hmass⟩ := hy
  obtain ⟨R, _, hR⟩ := p.exists_radius
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hp : p.Supported n := fun z hz => hR z (hn.trans hz)
  have hr := B.rate_nonneg (Nat.cast_nonneg n)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K := B.rate n * M + 2*n + 2
  have hK : 0 < K := by unfold K; positivity
  let δ := ε / K
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q, hq, hqs, hdist⟩ := happrox n p hp δ hd
  have hconv := h q (mem_iUnion_of_mem n hq)
  filter_upwards [hmass, Metric.tendsto_nhds.mp hconv δ hd, self_mem_nhdsWithin]
    with x hmx hh hpos
  change 0 < x at hpos
  rw [Real.dist_eq] at hh ⊢
  have hA := (unfolded_dist B (Y x) hp hqs hd.le (pow_pos hpos d) hdist).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmx hr) hd.le)
  have hB := Test.poisson_dist hp hqs hdist
  have hεt : ε = δ * (B.rate n * M + 2*n + 2) := (div_mul_cancel₀ ε hK.ne').symm
  let D := unfoldedAverage B p (Y x) (x^d)
  let A := unfoldedAverage B q (Y x) (x^d)
  linarith only [abs_sub_le D A p.poisson, abs_sub_le A q.poisson p.poisson,
    abs_sub_comm q.poisson p.poisson, hh, hA, hB, hεt, hd]

/-- The order of quantifiers in the scalar theorem matters. The exceptional
null set on the left can depend on p. The conclusion has one common null set. -/
theorem ae_poisson_of_forall_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Band} {d : ℕ} {Y : Ω → ℝ → Spectrum}
    (hm : ∀ᵐ ω ∂μ, BoundedMass d (Y ω))
    (ht : ∀ p : Test, ∀ᵐ ω ∂μ,
      Tendsto (fun h => unfoldedAverage (B ω) p (Y ω h) (h^d))
        (𝓝[>] (0 : ℝ)) (𝓝 p.poisson)) :
    ∀ᵐ ω ∂μ, PoissonLimit (B ω) d (Y ω) := by
  obtain ⟨T, hc, hT⟩ := countable_determining
  have ha := (ae_ball_iff hc).mpr (fun p _ => ht p)
  filter_upwards [hm, ha] with ω hω hω'
  exact hT _ _ _ hω hω'

end BerryTabor
