module

public import BerryTabor.DivisionCenterVector

@[expose] public section


/-! # Iterated norm estimates on columns moving by O(h) -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory Critical Stationary
open scoped ContDiff

variable {d n m : ℕ} {S : E d × E d → ℝ} {a : Domain d → ℂ}
    {t : ℝ} {x : E d} {I : ℝ → E d}

theorem emit_bound (hs : ContDiff ℝ ∞ S) (ht : 0 < t)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hf : FlatCore S t x (2*n) a)
    {K : ℝ} (hK : 0 ≤ K) (hi : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖I h - x‖ ≤ K*h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖emit hs ha hk t h (I h)‖ ≤ B*h^n := by
  induction n generalizing a with
  | zero =>
    have hm : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hz : Tendsto (fun h => I h - x) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero_norm' hi (by simpa only [mul_zero] using hm.const_mul K)
    have hI : Tendsto I (𝓝[>] 0) (𝓝 x) := by simpa using hz.add_const x
    simpa only [pow_zero,mul_one] using emit_bounded hs ht ha hk hI
  | succ n ih =>
    rw [Nat.mul_succ] at hf
    obtain ⟨b,g,hb,hkb,hfb,hg,he⟩ := reduce_center hs ht.ne' ha hk hf
    obtain ⟨B,hB,hb'⟩ := ih hb hkb hfb
    choose C hC hc using fun i => ih (hg i).1 (hg i).2.1 (hg i).2.2
    refine ⟨B + ∑ i, K*C i,add_nonneg hB (Finset.sum_nonneg fun i _ => mul_nonneg hK (hC i)),?_⟩
    filter_upwards [hi,hb',eventually_all.mpr hc,self_mem_nhdsWithin]
      with h hI hh hc (hp : 0 < h)
    rw [emit_reduce hs ha hk hb hkb (fun i => (hg i).1) (fun i => (hg i).2.1) (he h hp),
      add_mul,Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_smul,Real.norm_of_nonneg hp.le,pow_succ',mul_left_comm B]
      exact mul_le_mul_of_nonneg_left hh hp.le
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_mul ((PiLp.norm_apply_le _ _).trans hI) (hc i)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

end BerryTabor.Canonical.Division
