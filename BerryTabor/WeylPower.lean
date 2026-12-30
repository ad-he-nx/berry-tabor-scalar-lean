module

public import BerryTabor.WeylBound

@[expose] public section


/-! # The truncated coefficient sequence of a homogeneous term -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}


def mono (K m : ℕ) (a : Modes J E L) (i : ℕ) :=
  if i = m ∧ i < K then a else 0

def basic (θ : ℝ → J → E) (m : ℕ) (a : Modes J E L) :=
  liftPower m (fun h => quant θ h a)

omit [Fintype J] in
lemma mono_expand (θ : ℝ → J → E) (a : Modes J E L) {m : ℕ} (hm : m < K) :
    expand θ K (mono K m a) = basic θ m a := by
  funext h
  rw [expand,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
  · simp [mono,hm,basic,liftPower]
  intro i _ hi
  rw [mono,ite_eq_right_iff.mpr (by simp [hi]),quant_zero]
  apply ContinuousLinearMap.ext
  intro v
  change (h^i) • (0 : F J L) = 0
  exact smul_zero (h^i)

theorem basic_rep (θ : ℝ → J → E) (K m : ℕ) (ha : Nice a) :
    Represents θ K (basic θ m a) (mono K m a) := by
  by_cases hm : m < K
  · refine ⟨fun i => ?_,fun i hi => ?_,?_⟩
    · unfold mono
      split
      · exact ha
      · exact Nice.zero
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

end BerryTabor.Toroidal
