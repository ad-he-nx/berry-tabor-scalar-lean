module

public import BerryTabor.WeylBase
public import BerryTabor.MatchingWaveAlgebra

@[expose] public section


/-! # The finite-mode Weyl quantization is linear and has the prescribed matrix entries -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} (θ : ℝ → J → E) (h : ℝ)
    {a b : Modes J E L} {s : Finset L}

omit [Fintype J] in
lemma quant_supported (hs : Supported a s) :
    quant θ h a = ∑ k ∈ s, wave θ h k (mode a k) := by
  apply tsum_eq_sum
  intro k hk
  rw [hs k hk]
  exact wave_zero _ _ _

omit [Fintype J] in
theorem quant_sum (_ha : Nice a) (hs : Supported a s) :
    quant θ h a = ∑ k ∈ s, wave θ h k (mode a k) := quant_supported θ h hs

omit [Fintype J] in
theorem quant_zero : quant θ h (0 : Modes J E L) = 0 := by
  rw [quant_supported θ h (a := (0 : Modes J E L)) (s := ∅) (fun _ _ => rfl),Finset.sum_empty]

omit [Fintype J] in
theorem quant_spike (k : L) {f : J → E → ℂ} (_hf : Good f) :
    quant θ h (spike k f) = wave θ h k f := by
  classical
  have hs : Supported (spike k f) {k} := by
    intro l hl
    simp [mode_spike,show l ≠ k from mt Finset.mem_singleton.mpr hl]
  rw [quant_supported θ h hs,Finset.sum_singleton,mode_spike,ite_eq_left_iff.mpr (by simp)]


theorem quant_add (ha : Nice a) (hb : Nice b) :
    quant θ h (a+b) = quant θ h a + quant θ h b := by
  classical
  obtain ⟨s,hs⟩ := ha.finite
  obtain ⟨t,ht⟩ := hb.finite
  have h₁ : Supported a (s ∪ t) := fun _ hx => hs _ ((not_or.mp (mt Finset.mem_union.mpr hx)).1)
  have h₂ : Supported b (s ∪ t) := fun _ hx => ht _ ((not_or.mp (mt Finset.mem_union.mpr hx)).2)
  have h₃ : Supported (a+b) (s ∪ t) := by
    intro k hk
    rw [mode_add,h₁ k hk,h₂ k hk,add_zero]
  rw [quant_supported θ h h₃,quant_supported θ h h₁,quant_supported θ h h₂,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => wave_add θ h k (ha.good k).bounded (hb.good k).bounded

theorem quant_finset {ι : Type*} (s : Finset ι) {a : ι → Modes J E L}
    (ha : ∀ i ∈ s, Nice (a i)) :
    quant θ h (∑ i ∈ s, a i) = ∑ i ∈ s, quant θ h (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,quant_zero]
  | @insert i s hi ih =>
    have hh : ∀ j ∈ s, Nice (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,quant_add θ h
      (ha i (Finset.mem_insert_self _ _)) (Nice.sum s hh),ih hh]

theorem quant_entry (ha : Nice a) (j : J) (n k : L) :
    inner ℂ (e j (n+k)) ((quant θ h a) (e j n)) = a j (mid θ h k j n) k := by
  classical
  obtain ⟨s,hs⟩ := ha.finite
  have hh : Supported a (insert k s) := fun i hi => hs i (mt Finset.mem_insert_of_mem hi)
  rw [quant_supported θ h hh,sum_apply,inner_sum,
    Finset.sum_eq_single_of_mem k (Finset.mem_insert_self _ _)]
  · rw [wave_apply _ _ _ (ha.good k).bounded,inner_smul_right,
      inner_self_eq_norm_sq_to_K,e_norm]
    simp [mode]
  intro l _ hl
  rw [wave_apply _ _ _ (ha.good l).bounded,inner_smul_right,
    inner_e,e_apply]
  simp [Ne.symm hl]

end BerryTabor.Toroidal
