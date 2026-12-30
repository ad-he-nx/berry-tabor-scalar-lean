module

public import BerryTabor.RareRapidInteraction
public import BerryTabor.ConcentrationRapidDecay

@[expose] public section


/-!
# Absolute summability of the full two-mode expansion

A positive majorant on all pairs controls every fixed action derivative,
every output Fourier weight and every Taylor order. The same majorant
works at every intermediate value of the semiclassical parameter.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    {a b : Modes J E L}

theorem envelopes (ha : RapidModes a) (n N : ℕ) :
    ∃ B : L → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ k,
      Envelope (mode a k) n (B k / (1+‖k‖)^N) := by
  choose D hD hd hd' using fun i => ha.dominated i N
  let B : L → ℝ := fun k => ∑ i ∈ Finset.range (n+1), D i k
  have hB (k : L) : 0 ≤ B k := Finset.sum_nonneg fun i _ => hd i k
  refine ⟨B,summable_sum (fun i _ => hD i),hB,fun k =>
    ⟨ha.good k,div_nonneg (hB k) (by positivity),fun i hi j x => ?_⟩⟩
  rw [le_div_iff₀ (by positivity)]
  exact (hd' i k j x).trans (Finset.single_le_sum (fun m _ => hd m k)
    (Finset.mem_range.mpr (by omega)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology ↥L] in
private theorem absorb {k l : L} {z C A B : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (i N : ℕ) (hz : z ≤ C * (A/(1+‖k‖)^(i+N)) * (B/(1+‖l‖)^(i+N)) * (‖k‖+‖l‖)^i) :
    z * (1+‖k+l‖)^N ≤ C * (A*B) := by
  have hkl : 1 + (‖k‖+‖l‖) ≤ (1+‖k‖)*(1+‖l‖) := by
    nlinarith [mul_nonneg (norm_nonneg k) (norm_nonneg l)]
  have hs : ‖k‖+‖l‖ ≤ (1+‖k‖)*(1+‖l‖) := (le_add_of_nonneg_left zero_le_one).trans hkl
  have hw : 1+‖k+l‖ ≤ (1+‖k‖)*(1+‖l‖) :=
    (add_le_add_right (norm_add_le k l) 1).trans hkl
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
  rw [mul_assoc (_ * _ * _) _ _]
  calc
    _ ≤ C * (A/(1+‖k‖)^(i+N)) * (B/(1+‖l‖)^(i+N)) *
        (((1+‖k‖)*(1+‖l‖))^i * ((1+‖k‖)*(1+‖l‖))^N) := by gcongr
    _ = _ := by
      rw [← pow_add,mul_pow]
      field_simp

theorem interaction_dominated (ha : RapidModes a) (hb : RapidModes b) (i n N : ℕ) :
    ∃ C : L × L → ℝ, Summable C ∧ (∀ p, 0 ≤ C p) ∧ ∀ (k l : L) h j x,
      ‖iteratedFDeriv ℝ n (interaction i (mode a k) (mode b l) k l h j) x‖ *
        (1+‖k+l‖)^N ≤ C (k,l) := by
  obtain ⟨A,hA,hA',ha'⟩ := ha.envelopes (n+i) (i+N)
  obtain ⟨B,hB,hB',hb'⟩ := hb.envelopes (n+i) (i+N)
  refine ⟨fun p => binomial n * (A p.1 * B p.2),
    (hA.mul_of_nonneg hB hA' hB').mul_left _,
    fun p => mul_nonneg (binomial_nonneg _) (mul_nonneg (hA' _) (hB' _)),fun k l h j x => ?_⟩
  exact absorb (binomial_nonneg n) (hA' k) (hB' l) i N
    (interaction_le n i (ha' k) (hb' l) k l h j x)

theorem term_dominated (ha : RapidModes a) (hb : RapidModes b) (i n N : ℕ) :
    ∃ C : L × L → ℝ, Summable C ∧ (∀ p, 0 ≤ C p) ∧ ∀ (k l : L) j x,
      ‖iteratedFDeriv ℝ n (term (mode a k) (mode b l) k l i j) x‖ *
        (1+‖k+l‖)^N ≤ C (k,l) := by
  obtain ⟨C,hC,hC',hc⟩ := ha.interaction_dominated hb i n N
  refine ⟨_,hC.mul_left ‖(i.factorial:ℝ)⁻¹‖,
    fun p => mul_nonneg (norm_nonneg _) (hC' p),fun k l j x => ?_⟩
  rw [term,Pi.smul_apply,iteratedFDeriv_const_smul_apply
    ((smooth_interaction (ha.good k) (hb.good l) k l 0 i j).of_le (by simp)).contDiffAt,
    norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc _ _ _ _ _) (norm_nonneg _)

theorem term_bound (ha : RapidModes a) (hb : RapidModes b) (i : ℕ) :
    ∃ B : L × L → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧ ∀ (k l : L) j x,
      ‖term (mode a k) (mode b l) (k:E) (l:E) i j x‖ ≤ B (k,l) := by
  simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using ha.term_dominated hb i 0 0

end BerryTabor.Toroidal.RapidModes
