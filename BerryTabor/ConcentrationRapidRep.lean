module

public import BerryTabor.ConcentrationRapidUnique
public import BerryTabor.WeylPower
public import BerryTabor.RapidBase

@[expose] public section


/-!
# Rapid Weyl expansions form a real vector space

The norm-convergent angular series allows finite-order expansions,
with the same operator-norm remainder as for individual modes.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Topology Symbol
open scoped ComplexConjugate

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}

namespace Represents

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem of_error (θ : ℝ → J → E) (h : Remainder K Q) :
    Represents θ K Q 0 := by
  refine ⟨fun _ => RapidModes.zero, fun _ => Uniform.zero, fun _ _ => rfl,?_⟩
  simpa using h

theorem add (hp : Represents θ K Q p) (hr : Represents θ K W r) :
    Represents θ K (Q+W) (p+r) := by
  refine ⟨fun i => (hp.nice i).add (hr.nice i),
    fun i => (hp.uniform i).add (hr.uniform i),fun i hi => ?_,?_⟩
  · rw [Pi.add_apply,hp.trunc i hi,hr.trunc i hi,add_zero]
  have he : expand θ K (p+r) = expand θ K p + expand θ K r := by
    funext h
    simp only [expand,Pi.add_apply,fun i => quant_add θ h (hp.nice i) (hr.nice i),
      smul_add,Finset.sum_add_distrib]
  rw [he,add_sub_add_comm]
  exact hp.error.add hr.error

theorem smul (hp : Represents θ K Q p) (t : ℝ) :
    Represents θ K (t • Q) (t • p) := by
  refine ⟨fun i => (hp.nice i).smul t,fun i => (hp.uniform i).smul t,fun i hi => ?_,?_⟩
  · rw [Pi.smul_apply,hp.trunc i hi,smul_zero]
  have he : expand θ K (t • p) = t • expand θ K p := by
    funext h
    simp only [expand,Pi.smul_apply,fun i => quant_smul θ h t (hp.nice i),Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he]
  have heq : t • (Q - expand θ K p) = t • Q - t • expand θ K p := by
    funext h
    simp only [Pi.smul_apply,Pi.sub_apply]
    exact smul_sub _ _ _
  exact heq ▸ hp.error.smul t

end Represents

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

theorem basic_rep (θ : ℝ → J → E) (K m : ℕ) (ha : RapidModes a) (hu : Uniform a) :
    Represents θ K (basic θ m a) (mono K m a) := by
  by_cases hm : m < K
  · refine ⟨fun i => ?_,fun i => ?_,fun i hi => ?_,?_⟩
    · unfold mono
      split
      · exact ha
      · exact RapidModes.zero
    · unfold mono
      split
      · exact hu
      · exact Uniform.zero
    · simp [mono,not_lt.mpr hi]
    · rw [mono_expand θ a hm,sub_self]
      exact Remainder.zero
  · have he : mono K m a = 0 := by
      funext i
      simp only [mono,Pi.zero_apply]
      split
      · omega
      · rfl
    rw [he]
    exact .of_error _ ((lift_order m (quant_bound θ ha)).weaken (by omega))

theorem Represents.sum {ι : Type*} (s : Finset ι) {x : ι → Family (Op J L)}
    {u : ι → ℕ → Modes J E L} (h : ∀ i ∈ s, Represents θ K (x i) (u i)) :
    Represents θ K (∑ i ∈ s, x i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .of_error _ Remainder.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Represents.perturb (hp : Represents θ K Q p) (herr : Remainder K (W-Q)) :
    Represents θ K W p := by
  have hh := (of_error θ herr).add hp
  rwa [sub_add_cancel,zero_add] at hh

end BerryTabor.Toroidal.RapidModes

