module

public import BerryTabor.CubeJets
public import BerryTabor.RarePrincipalFull

@[expose] public section


/-! # A strictly increasing background yields a uniform family of submersions -/
noncomputable section
namespace BerryTabor.Cube
open Probe Probe.Jets Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core Principal axis partial₀)

variable {d : ℕ} {H : Point d → ℝ} {N : ℕ}

lemma axis_norm (d : ℕ) : ‖axis d‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  unfold axis
  split <;> simp

lemma small_deriv (hH : ContDiff ℝ ∞ H) (hN : 1 ≤ N) (ξ : Draw d) (x : Point d) :
    |partial₀ (proposed H N ξ) x - partial₀ H x| < dyadic N := by
  have hh : ‖fderiv ℝ ((atlas d).probe N ξ).val x‖ < dyadic N := by
    simpa only [Atlas.probe, norm_iteratedFDeriv_one] using (atlas d).small N (dyadic_pos N) ξ hN x
  have hd := ((hH.differentiable (by simp) x).hasFDerivAt.add
    ((((atlas d).probe N ξ).smooth.differentiable (by simp)) x).hasFDerivAt).fderiv
  unfold partial₀ proposed
  change |fderiv ℝ (H + ((atlas d).probe N ξ).val) x (axis d) - _| < _
  rw [hd,add_apply,add_sub_cancel_left,← Real.norm_eq_abs]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (axis_norm _))).trans_lt hh

lemma min_deriv (hH : ContDiff ℝ ∞ H) (hp : ∀ x ∈ core 0 1, 0 < partial₀ H x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ core 0 1, 2*m ≤ partial₀ H x := by
  have hc : Continuous (partial₀ H) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hn : (core (0 : Point d) 1).Nonempty :=
    ⟨0,left_mem_Icc.mpr fun k => by simp [Rare.Box.shift]⟩
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  refine ⟨partial₀ H y/2, half_pos (hp y hy), fun x hx => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hmin hx


theorem principal (hH : ContDiff ℝ ∞ H) (hp : ∀ x ∈ core 0 1, 0 < partial₀ H x) :
    ∀ᶠ N in atTop, ∃ G : Principal d (Draw d), G.F = proposed H N := by
  obtain ⟨m,hm,hlo⟩ := min_deriv hH hp
  filter_upwards [dyadic_tendsto_zero.eventually (gt_mem_nhds hm),
    eventually_ge_atTop 1] with N hε hN
  have lower (ξ : Draw d) (x : Point d) (hx : x ∈ core 0 1) :
      m ≤ partial₀ (proposed H N ξ) x := by
    have hh := (abs_lt.mp (small_deriv hH hN ξ x)).1
    change dyadic N < m at hε
    linarith [hlo x hx]
  have h := joint H N hH
  exact ⟨Principal.ofCompact (proposed H N) (fun ξ =>
    (smooth H N hH ξ).of_le (by simp)) h.continuous h.derivative.continuous
      h.derivative.derivative.continuous hm lower, rfl⟩

def sectionMap (d : ℕ) : Probe.Section (atlas d 0) where
  lift := id
  smooth := contDiff_id
  domain := Metric.ball 0 2
  isOpen := Metric.isOpen_ball
  cutoff _ hx := ((bump d).eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  coord x hx i := by
    change bump d x * x i = x i
    rw [((bump d).eventuallyEq_one_of_mem_ball hx).eq_of_nhds,Pi.one_apply,one_mul]

lemma regular (hH : ContDiff ℝ ∞ H) (N : ℕ) :
    ∀ᵐ ξ ∂draws d, ∀ᵐ x ∂volume.restrict (core 0 1), Regular (proposed H N ξ) x := by
  filter_upwards [(atlas d).regular_ae N (dyadic_pos N) 0 (sectionMap d) H hH] with ξ hξ
  refine ae_mono (Measure.restrict_mono ?_ le_rfl) hξ
  intro x hx
  change x ∈ Metric.ball 0 2
  rw [Metric.mem_ball,dist_zero_right]
  refine lt_of_le_of_lt ?_ one_lt_two
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 i)]
  simpa [Rare.Box.shift] using hx.2 i

end BerryTabor.Cube

