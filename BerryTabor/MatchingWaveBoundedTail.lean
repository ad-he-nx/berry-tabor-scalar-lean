module

public import BerryTabor.MatchingWaveBounded

@[expose] public section


/-!
# Rapid truncation and norm estimates without compact action support
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification

variable {d : ℕ}

theorem Controlled.retain {a : Modes Unit (Space d) (lattice d)} (ha : Controlled a) (h : ℝ) :
    Controlled (RapidModes.retain h a) := by
  obtain ⟨B,hB,hB',hb⟩ := ha
  refine ⟨B,hB,hB',fun k j x => ?_⟩
  unfold RapidModes.retain
  split_ifs
  · exact hb _ _ _
  rw [norm_zero]
  exact hB' k

theorem Controlled.minus {a b : Modes Unit (Space d) (lattice d)}
    (ha : Controlled a) (hb : Controlled b) : Controlled (a-b) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b]
  exact ha.add (hb.smul _)

theorem coupling_bound {a : ℕ → Modes Unit (Space d) (lattice d)} (θ : Offset d)
    (ha : ∀ i, Controlled (a i)) :
    Remainder 1 (fun h => ∑ i ∈ Finset.Ico 1 (order d), h^i • quant θ h (a i)) := by
  have he : (fun h => ∑ i ∈ Finset.Ico 1 (order d), h^i • quant θ h (a i)) =
      ∑ i ∈ Finset.Ico 1 (order d), liftPower i (fun h => quant θ h (a i)) := by
    funext h
    simp only [Finset.sum_apply,liftPower]
  rw [he]
  refine Remainder.sum _ fun i hi => (lift_order i ((ha i).remainder θ)).weaken ?_
  exact (Finset.mem_Ico.mp hi).1

theorem Lower.short_bound (A : Lower d) (θ : Offset d) : Remainder 1 (A.shortCoupling θ) := by
  have h := coupling_bound θ (fun i => (A.nice i).controlled)
  change Remainder 1 (A.coupling θ) at h
  have he := h.sub (A.coupling_error θ 1)
  rwa [sub_sub_cancel] at he

namespace BoundedLower

variable (A : BoundedLower d) (θ : Offset d)

theorem dominated (i N : ℕ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ k j x,
      ‖A.a i j x k‖ * (1+‖k‖)^N ≤ B k := by
  let p := Module.finrank ℤ (lattice d) + 1
  obtain ⟨C,hC,hc⟩ := A.decay i (N+p)
  refine ⟨fun k => C * ((1+‖k‖)^p)⁻¹,(summable_weight _ (Nat.lt_succ_self _)).mul_left _,
    fun k => by positivity,fun k j x => ?_⟩
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact hc j x k

theorem controlled (i : ℕ) : Controlled (A.a i) := by
  simpa only [Controlled,pow_zero,mul_one] using A.dominated i 0

theorem retained_error (i K : ℕ) :
    Remainder K ((fun h => quant θ h (A.a i)) - fun h => short θ h (A.a i)) := by
  obtain ⟨B,hB,hB',hb⟩ := A.dominated i K
  refine ⟨∑' k, B k,tsum_nonneg hB',?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  let a := A.a i
  let b := a - retain h a
  have ha : Controlled a := A.controlled i
  have he : quant θ h a - short θ h a = quant θ h b := by
    apply sub_eq_iff_eq_add.mpr
    rw [short,← (ha.minus (ha.retain h)).linear θ h (ha.retain h),sub_add_cancel]
  have hw (k : lattice d) : ‖wave θ h k (mode b k)‖ ≤ B k * h^K := by
    apply wave_norm_le θ h k (mul_nonneg (hB' k) (pow_nonneg hh.le _))
    intro j x
    by_cases hk : |h| * ‖k‖ ≤ 1
    · simp only [b,mode,Pi.sub_apply,retain,ite_eq_left hk,sub_self,norm_zero]
      exact mul_nonneg (hB' k) (pow_nonneg hh.le K)
    have hk' : 1 ≤ (1+‖k‖)*h := by
      rw [abs_of_pos hh] at hk
      linarith
    simp only [b,mode,Pi.sub_apply,retain,ite_eq_right hk,sub_zero]
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := K) hk')).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb k j x) (pow_nonneg hh.le K)
  rw [Pi.sub_apply,he,quant,← tsum_mul_right]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw (hB.mul_right (h^K))
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hw (hB.mul_right _))

theorem coupling_error (K : ℕ) : Remainder K (A.coupling θ - A.shortCoupling θ) := by
  let R (i : ℕ) := (fun h => quant θ h (A.a i)) - fun h => short θ h (A.a i)
  have he : A.coupling θ - A.shortCoupling θ =
      ∑ i ∈ Finset.Ico 1 (order d), liftPower i (R i) := by
    funext h
    simp only [Pi.sub_apply,coupling,shortCoupling,Finset.sum_apply,liftPower,R,
      smul_sub,Finset.sum_sub_distrib]
  rw [he]
  exact Remainder.sum _ fun i _ =>
    (lift_order i (A.retained_error θ i K)).weaken (by omega)

theorem short_bound : Remainder 1 (A.shortCoupling θ) := by
  have he := (coupling_bound θ A.controlled).sub (A.coupling_error θ 1)
  change Remainder 1 (A.coupling θ - (A.coupling θ - A.shortCoupling θ)) at he
  rwa [sub_sub_cancel] at he

theorem coupling_sa (h : ℝ) : IsSelfAdjoint (A.coupling θ h) := by
  change star (A.coupling θ h) = _
  erw [coupling,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (quant θ h (A.a i)),star_smul,
    (A.controlled i).adjoint θ h,A.hermitian]
  simp

theorem shortCoupling_sa (h : ℝ) : IsSelfAdjoint (A.shortCoupling θ h) := by
  change star (A.shortCoupling θ h) = _
  erw [shortCoupling,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : star (short θ h (A.a i)) = short θ h (A.a i) := by
    rw [short,((A.controlled i).retain h).adjoint,retain_adjoint,A.hermitian]
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (short θ h (A.a i)),star_smul,hs]
  simp

end BoundedLower
end BerryTabor.Toroidal.RapidModes
