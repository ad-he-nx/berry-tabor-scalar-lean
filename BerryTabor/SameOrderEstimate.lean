module

public import BerryTabor.MatchingLocalFourierGain

@[expose] public section


/-!
# Full-order symbol remainders

The lower term h b need not gain a power of momentum. We switch
the cutoff and regularizer with the full symbol. Only after localization
do we perturb to the fixed principal matrix.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}

structure SameOrder (A : Principal d) (a : ℝ → Label d → Point d → ℂ) (m : ℕ) : Prop where
  growth : ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, level A.weight m ξ ≤ M
  bounds : ∀ r : ℕ, ∃ (N : ℕ) (D : Label d → ℝ), (∀ k, 0 ≤ D k) ∧
    Summable (fun k => D k * freq k ^ r) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k l n,
      let ξ := latticePoint h n
      ‖a h k ξ‖ ≤ D k * A.weight ξ ∧
      ‖a h k (latticePoint h (n+l)) - a h k ξ‖ ≤
        h * D k * freq l ^ N * level A.weight 1 ξ
  residual : ∃ B : Label d → ℝ, (∀ k, 0 ≤ B k) ∧ Summable B ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k n, let ξ := latticePoint h n
      ‖A.mode k ξ - a h k ξ‖ ≤ h * B k * A.weight ξ

namespace SameOrder

variable {A : Principal d} {a : ℝ → Label d → Point d → ℂ} {m : ℕ}

theorem scale_error (ho : SameOrder A a m) (j : ℕ) :
    ∃ (N : ℕ) (B : Label d → ℝ), Summable B ∧ (∀ k, 0 ≤ B k) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        MatrixError (a h) (a h) (level A.weight (j+1)) (scale j m t) N B h := by
  obtain ⟨N,D,hD,hs,hb⟩ := ho.bounds (j+1)
  let L := coordBound d
  let C := (1+L)^(j+1) * (1+L)^(j+1) * ((j:ℝ)+m+2)
  have hl : 0 ≤ L := norm_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨N+(j+1),fun k => D k * freq k ^ (j+1) * C,hs.mul_right _,
    fun k => mul_nonneg (mul_nonneg (hD k) (pow_nonneg (zero_le_one.trans (freq_ge k)) _)) hC,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he (hh : 0 < h) (hh' : h < 1)
  intro t ht ht' k l n
  have hk := zero_le_one.trans (freq_ge k)
  have hu := zero_le_one.trans (freq_ge l)
  have hm (r s : Label d) : ‖latticePoint h (s+r) - latticePoint h s‖ ≤ h*(L*freq r) :=
    (latticeStep h hh r s).trans_eq (mul_assoc _ _ _)
  obtain ⟨h₁,h₂⟩ := he k l n
  simp only [level,decay,pow_one] at h₂
  have h₃ : ‖a h k (latticePoint h n) - a h k (latticePoint h n)‖ ≤
      h * D k * (A.weight (latticePoint h n) * damp 1 (latticePoint h n)) := by
    rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg hh.le (hD k))
      (mul_nonneg (A.pos _).le (damp_pos zero_le_one _).le)
  have hr (k : Label d) : 1+L*freq k ≤ (1+L)*freq k := by linarith [freq_ge k]
  have hw := (A.pos (latticePoint h n)).le
  refine (switch_scalar j m ht ht' hh hh'.le (mul_nonneg hl hu) (mul_nonneg hl hk)
    (hD k) (one_le_pow₀ (freq_ge l)) hw (hm _ _) (hm _ _) h₁ h₂ h₃).trans ?_
  have hd := (decay_pos (j+1) (latticePoint h n)).le
  have hp := hD k
  calc
    _ ≤ h * D k * freq l ^ N *
        (((1+L)*freq l)^(j+1) * ((1+L)*freq k)^(j+1)) *
        ((j:ℝ)+m+2)*(A.weight (latticePoint h n)*decay (j+1) (latticePoint h n)) := by
      gcongr <;> apply hr
    _ = _ := by unfold C level; rw [mul_pow,mul_pow,pow_add (freq l)]; ring

end SameOrder
end BerryTabor.Toroidal.FourierLocal
