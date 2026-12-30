module

public import BerryTabor.UnityMatchingTaylor

@[expose] public section


/-! # The finite jet gives the required Taylor remainder uniformly in momentum -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}

namespace Coefficients
variable {C : Coefficients P k N} {f : X → ℝ}
    {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}


namespace Taylor

variable (ht : C.Taylor W f a)
include ht

omit [BorelSpace M] in
theorem remainder (hn : accuracy d ≤ N+1) (hr : 0 < r)
    (hd : 0 < δ) (ha : JointBounds a δ r) :
    ∃ (j : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x ξ, ‖a h (x,ξ) - C.polynomial W f (h,x,ξ)‖ ≤
        D * h^accuracy d * (1+‖ξ‖)^j := by
  obtain ⟨j,hj⟩ := JointBounds.poly d hr
  obtain ⟨B,hB,hb⟩ := ha.parameter_bound (N+1)
  refine ⟨j,B / (N.factorial:ℝ),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd),
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h (hp : 0 < h) (hl : h < δ) (hu : h < 1) x ξ
  let g := fun t => a t (x,ξ)
  have he (t : ℝ) (hy : t ∈ Icc 0 δ) :
      ‖iteratedDerivWithin (N+1) g (Icc 0 δ) t‖ ≤ B * (1+‖ξ‖)^j := by
    have hg : ContDiff ℝ (↑(N+1 : ℕ)) g := (ha.smooth_h _).of_le (by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd) hg.contDiffAt hy]
    exact (hb t hy (x,ξ)).trans (mul_le_mul_of_nonneg_left (hj ξ) hB)
  have hg : ContDiffOn ℝ (N+1) g (Icc 0 δ) :=
    ((ha.smooth_h (x,ξ)).of_le (by simp)).contDiffOn
  have hh := taylor_mean_remainder_bound hg (show h ∈ Icc 0 δ from ⟨hp.le,hl.le⟩) he
  unfold g at hh
  rw [ht.eval hd ha,sub_zero] at hh
  apply hh.trans
  rw [show B * (1+‖ξ‖)^j * h^(N+1) / (N.factorial:ℝ) =
    B / (N.factorial:ℝ) * h^(N+1) * (1+‖ξ‖)^j by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hu.le hn) (by positivity))
    (by positivity)

omit [BorelSpace M] in
theorem estimate (hn : accuracy d ≤ N+1) (hr : 0 < r)
    (hd : 0 < δ) (ha : JointBounds a δ r) {K : Set (E d)} (hk : IsCompact K)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∉ K, ∀ ξ, a h (x,ξ) = 0) :
    ∃ (L : Set (E d)) (j : ℕ) (D : ℝ), IsCompact L ∧ 0 ≤ D ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ B ≥ D,
        Plane.Tail.Estimate (a h - fun w => C.polynomial W f (h,w)) L j (B*h^accuracy d) := by
  obtain ⟨j,D,hD,he⟩ := ht.remainder hn hr hd ha
  have hg := ht.growth hr hd ha
  refine ⟨K ∪ tsupport W.outerCut.val,j,D,hk.union W.outerCut.compact,hD,?_⟩
  filter_upwards [hs,he,self_mem_nhdsWithin] with h hs' he' (hp : 0 < h) B hB
  refine ⟨(ha.smooth_slices h).continuous.sub
    ((C.growth W f hg).1.continuous.comp (continuous_const.prodMk continuous_id)),?_,?_⟩
  · intro x hx ξ
    have hu : C.polynomial W f (h,x,ξ) = 0 :=
      Classical.byContradiction fun ht => hx (.inr (C.support W f h x ξ ht))
    exact sub_eq_zero.mpr ((hs' x (fun he => hx (.inl he)) ξ).trans hu.symm)
  · intro x ξ
    exact (he' x ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity))

end Taylor
end Coefficients
end BerryTabor.Canonical.Unity
