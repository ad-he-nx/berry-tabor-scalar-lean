module

public import BerryTabor.Modes

@[expose] public section


/-! # Linear operations and finite mode decomposition -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Set

variable {E J Λ : Type} {a b : Modes J E Λ}

theorem mode_zero (k : Λ) : mode (0 : Modes J E Λ) k = 0 := rfl
theorem mode_add (a b : Modes J E Λ) (k : Λ) : mode (a+b) k = mode a k + mode b k := rfl
theorem mode_smul (t : ℝ) (a : Modes J E Λ) (k : Λ) : mode (t • a) k = t • mode a k := rfl
theorem mode_sum {ι : Type*} (s : Finset ι) (f : ι → Modes J E Λ) (k : Λ) :
    mode (∑ i ∈ s, f i) k = ∑ i ∈ s, mode (f i) k := by
  ext j x
  simp only [mode,Finset.sum_apply]

theorem Supported.decompose {s : Finset Λ} (hd : Supported a s) :
    a = ∑ k ∈ s, spike k (mode a k) := by
  classical
  apply ext_mode
  intro l
  simp only [mode_sum,mode_spike,Finset.sum_ite_eq]
  split
  · rfl
  · exact hd _ ‹_›

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Nice

theorem zero : Nice (0 : Modes J E Λ) :=
  ⟨fun _ => Good.zero _ _,∅,fun _ _ => rfl⟩

theorem add (ha : Nice a) (hb : Nice b) : Nice (a+b) := by
  classical
  obtain ⟨s,hs⟩ := ha.finite
  obtain ⟨t,ht⟩ := hb.finite
  refine ⟨fun i => (ha.good i).add (hb.good i),s ∪ t,fun k hk => ?_⟩
  rw [Finset.mem_union,not_or] at hk
  rw [mode_add,hs k hk.1,ht k hk.2,add_zero]

theorem smul (ha : Nice a) (t : ℝ) : Nice (t • a) := by
  obtain ⟨s,hs⟩ := ha.finite
  refine ⟨fun i => (ha.good i).smul t,s,fun k hk => ?_⟩
  rw [mode_smul,hs k hk,smul_zero]

theorem neg (ha : Nice a) : Nice (-a) := by simpa using ha.smul (-1)
theorem sub (ha : Nice a) (hb : Nice b) : Nice (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem single {f : J → E → ℂ} (k : Λ) (hf : Good f) : Nice (spike k f) := by
  classical
  refine ⟨fun l => ?_,{k},fun l hl => ?_⟩
  · rw [mode_spike]
    split
    · exact hf
    · exact Good.zero _ _
  · simp [mode_spike,show l ≠ k from mt Finset.mem_singleton.mpr hl]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Modes J E Λ}
    (h : ∀ i ∈ s, Nice (f i)) : Nice (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Nice
end BerryTabor.Toroidal
