module

public import BerryTabor.WeylRep

@[expose] public section


/-! # Boundedness and scaling of norm remainders -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}


def liftPower (m : ℕ) (Q : Family (Op J L)) : Family (Op J L) := fun h => h^m • Q h

omit [NormedSpace ℝ E] [Fintype J] in
lemma lift_order (m : ℕ) (hq : Remainder K Q) : Remainder (m+K) (liftPower m Q) := by
  obtain ⟨C,hC,hq⟩ := hq
  refine ⟨C,hC,?_⟩
  filter_upwards [hq,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  rw [liftPower,norm_smul,Real.norm_of_nonneg (by positivity),pow_add,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

lemma quant_bound (θ : ℝ → J → E) (ha : Nice a) :
    Remainder 0 (fun h => quant θ h a) := by
  obtain ⟨s,hs⟩ := ha.finite
  choose B hB hb using fun k => (ha.good k).bound
  refine ⟨∑ k ∈ s, B k,Finset.sum_nonneg fun k _ => hB k,Eventually.of_forall fun h => ?_⟩
  change ‖quant θ h a‖ ≤ _
  rw [quant_supported θ h hs,pow_zero,mul_one]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => wave_norm_le θ h k (hB k) (hb k))

omit [Fintype J] in
lemma expand_sum (θ : ℝ → J → E) (K : ℕ) (p : ℕ → Modes J E L) :
    expand θ K p = ∑ i ∈ Finset.range K, liftPower i (fun h => quant θ h (p i)) := by
  funext h
  simp only [expand,liftPower,Finset.sum_apply]

theorem Represents.expand_bound (hp : Represents θ K Q p) : Remainder 0 (expand θ K p) := by
  rw [expand_sum]
  exact Remainder.sum _ fun i _ => (lift_order i (quant_bound θ (hp.nice i))).weaken (Nat.zero_le _)

theorem Represents.bounded (hp : Represents θ K Q p) : Remainder 0 Q := by
  have hh := (hp.error.weaken (Nat.zero_le _)).add hp.expand_bound
  rwa [sub_add_cancel] at hh

theorem Represents.mul_error (hp : Represents θ K Q p) (hr : Represents θ K W r) :
    Remainder K (Q * W - expand θ K p * expand θ K r) := by
  have h₁ := hp.error.mul hr.bounded
  have h₂ := hp.expand_bound.mul hr.error
  rw [Nat.zero_add] at h₂
  rw [sub_mul] at h₁
  rw [mul_sub] at h₂
  simpa only [sub_add_sub_cancel,Nat.add_zero] using h₁.add h₂

end BerryTabor.Toroidal
