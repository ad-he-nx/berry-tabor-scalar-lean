module

public import BerryTabor.LocalLaw

@[expose] public section


/-! # Simultaneous convergence for rational energy intervals -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

lemma Profile.integrable (r : Profile) (p : Test) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (r.laplace p) ν :=
  integrable_unit (r.laplace_measurable p) (r.laplace_mem p)

lemma Profile.laplace_dist (r : Profile) {K : ℝ} (hK : ∀ e, r.r e ≤ K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : Test} {n : ℕ}
    (hp : p.Supported n) (hq : q.Supported n)
    {δ : ℝ} (h : ∀ x, |p.factor x - q.factor x| ≤ δ) :
    |(∫ e, r.laplace p e ∂μ) - ∫ e, r.laplace q e ∂μ| ≤ 2 * n * δ * K := by
  rw [← integral_sub (r.integrable p _) (r.integrable q _)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ _ : ℝ, 2 * n * δ * K ∂μ := by
      apply integral_mono ((r.integrable p μ).sub (r.integrable q μ)).abs (integrable_const _)
      intro e
      apply (Rare.exp_neg_distance (r.target_nonneg p e) (r.target_nonneg q e)).trans
      rw [target, target, ← sub_mul, abs_mul, abs_of_nonneg (r.nonneg _)]
      exact mul_le_mul (Test.mass_dist hp hq h) (hK _) (r.nonneg _)
        ((abs_nonneg _).trans (Test.mass_dist hp hq h))
    _ = _ := by simp

lemma interval_law_dense {a b : ℝ} (hab : a < b) {d : ℕ} {X : ℝ → Spectrum} {r : Profile}
    (hb : BoundedMass d X) (p : Test) {n : ℕ} (hp : p.Supported n)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ q : Test, q.Supported n ∧
      (∀ x, |p.factor x - q.factor x| ≤ δ) ∧ IntervalLaw d X r q a b) :
    IntervalLaw d X r p a b := by
  obtain ⟨M, hM, hm⟩ := hb
  obtain ⟨K, hK⟩ := r.bounded
  have hk := (r.nonneg 0).trans (hK 0)
  let B := Band.physical hab
  have hr := B.rate_nonneg (Nat.cast_nonneg n)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let D := B.rate n * M + 2*n*K + 2
  have hD : 0 < D := by unfold D; positivity
  let δ := ε / D
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q, hq, hdist, hconv⟩ := ha δ hd
  filter_upwards [hm, Metric.tendsto_nhds.mp hconv δ hd, self_mem_nhdsWithin]
    with x hmx hh hpos
  change 0 < x at hpos
  rw [Real.dist_eq] at hh ⊢
  have hA := (unfolded_dist B (X x) hp hq hd.le (pow_pos hpos d) hdist).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmx hr) hd.le)
  have hL := r.laplace_dist hK B.μ hp hq hdist
  have hεδ : ε = δ * (B.rate n * M + 2*n*K + 2) := (div_mul_cancel₀ ε hD.ne').symm
  let val := fun t => ∫ e, physicalTest t (X x) (x^d) e ∂uniformBand a b
  let lim := fun t => ∫ e, r.laplace t e ∂uniformBand a b
  change |val p - val q| ≤ _ at hA
  change |lim p - lim q| ≤ _ at hL
  change |val p - lim p| < ε
  change |val q - lim q| < δ at hh
  linarith only [abs_sub_le (val p) (val q) (lim p), abs_sub_le (val q) (lim q) (lim p),
    abs_sub_comm (lim q) (lim p), hh, hA, hL, hεδ, hd]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Countable mesh events suffice even when the profiles and regularity
conditions depend on the sampled Hamiltonian. -/
theorem ae_rational_law {μ : Measure Ω} {good : Ω → Prop} {d : ℕ}
    {X : Ω → ℝ → Spectrum} {r : Ω → Profile}
    (hb : ∀ᵐ ω ∂μ, good ω → BoundedMass d (X ω))
    (ht : ∀ (a b : ℚ) (hab : a < b) (p : Test), Trial μ good d X r p
      (show (a : ℝ) < b by exact_mod_cast hab)) :
    ∀ᵐ ω ∂μ, good ω → RationalLaw d (X ω) (r ω) := by
  choose T hT happrox using Test.countable_supported
  have hall : ∀ᵐ ω ∂μ, ∀ (a b : ℚ), a < b → ∀ n, ∀ p ∈ T n, good ω →
      IntervalLaw d (X ω) (r ω) p a b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun hab =>
      ae_all_iff.mpr fun n => (ae_ball_iff (hT n)).mpr fun p _ => ?_
    exact (ht a b hab p).ae_limit
  filter_upwards [hb, hall] with ω hω hω'
  intro hg a b hab p
  obtain ⟨R, _, hR⟩ := p.exists_radius
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hp : p.Supported n := fun z hz => hR z (hn.trans hz)
  refine interval_law_dense (by exact_mod_cast hab) (hω hg) p hp fun δ hδ => ?_
  obtain ⟨q, hq, hqs, hdist⟩ := happrox n p hp δ hδ
  exact ⟨q, hqs, hdist, hω' a b hab n q hq hg⟩

end BerryTabor
