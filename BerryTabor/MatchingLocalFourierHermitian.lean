module

public import BerryTabor.StationaryFamily
public import BerryTabor.RareBox

@[expose] public section


/-! # Hermitian symmetry of the stationary phase coefficients -/

noncomputable section
namespace BerryTabor.Stationary
open Filter Topology
open scoped ComplexConjugate

theorem Expansion.hermitian {m : ℕ} (A : Expansion (E m) (Rare.Box.Label m))
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x w, A.value h x (-w) = conj (A.value h x w))
    (j : ℕ) (x : E m) (w : Rare.Box.Label m) :
    A.coeff j x (-w) = conj (A.coeff j x w) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨B,_,_,hb⟩ := A.error (j+1)
    let C := B (-w) + B w
    have hl : Tendsto (fun h : ℝ => C*h) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hl ?_
    filter_upwards [he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with h hs (hp : 0 < h) (hu : h < 1)
    have h₁ := hb h hp hu.le x (-w)
    have h₂ := hb h hp hu.le x w
    rw [← Complex.norm_conj,map_sub,map_sum] at h₂
    simp only [map_mul,map_pow,Complex.conj_ofReal] at h₂
    rw [hs x w,Finset.sum_range_succ] at h₁
    rw [Finset.sum_range_succ] at h₂
    have hi : (∑ k ∈ Finset.range j, (h:ℂ)^k * A.coeff k x (-w)) =
        ∑ k ∈ Finset.range j, (h:ℂ)^k * conj (A.coeff k x w) :=
      Finset.sum_congr rfl fun k hk =>
        congrArg ((h:ℂ)^k * ·) (ih k (Finset.mem_range.mp hk))
    rw [hi] at h₁
    have hr := (norm_sub_le _ _).trans (add_le_add h₂ h₁)
    rw [sub_sub_sub_cancel_left,add_sub_add_left_eq_sub,← mul_sub,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg hp.le] at hr
    apply le_of_mul_le_mul_left _ (pow_pos hp j)
    exact hr.trans_eq (by unfold C; rw [pow_succ]; ring)

end BerryTabor.Stationary
