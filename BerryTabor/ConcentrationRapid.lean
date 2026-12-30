module

public import BerryTabor.MatchingWaveUnique
public import BerryTabor.ConcentrationWave

@[expose] public section


/-!
# Norm-convergent Weyl quantization

A summable majorant for the mode suprema suffices for the Weyl matrix,
linearity and the adjoint. None of these statements needs a cutoff in
the angular frequency or in the action variables.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Topology Symbol
open scoped ComplexConjugate

variable {E J Λ : Type} {a b : Modes J E Λ}

def Controlled (a : Modes J E Λ) : Prop :=
  ∃ B : Λ → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ k j x, ‖a j x k‖ ≤ B k

theorem Controlled.bounded (ha : Controlled a) (k : Λ) : Bounded (mode a k) := by
  obtain ⟨B,_,_,hb⟩ := ha
  exact ⟨B k,hb k⟩

theorem Controlled.zero : Controlled (0 : Modes J E Λ) :=
  ⟨0,summable_zero,fun _ => le_rfl,fun _ _ _ => le_of_eq norm_zero⟩

theorem Controlled.add (ha : Controlled a) (hb : Controlled b) : Controlled (a+b) := by
  obtain ⟨A,hA,hA',ha⟩ := ha
  obtain ⟨B,hB,hB',hb⟩ := hb
  exact ⟨fun k => A k + B k,hA.add hB,fun k => add_nonneg (hA' k) (hB' k),
    fun k j x => (norm_add_le _ _).trans (add_le_add (ha k j x) (hb k j x))⟩

theorem Controlled.smul (ha : Controlled a) (t : ℂ) : Controlled (t • a) := by
  obtain ⟨A,hA,hA',ha⟩ := ha
  refine ⟨fun k => ‖t‖ * A k,hA.mul_left _,fun k => mul_nonneg (norm_nonneg _) (hA' k),?_⟩
  intro k j x
  change ‖t • a j x k‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ha k j x) (norm_nonneg _)

theorem Controlled.sum {ι : Type*} (s : Finset ι) {f : ι → Modes J E Λ}
    (h : ∀ i ∈ s, Controlled (f i)) : Controlled (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Submodule ℤ E}
    (θ : ℝ → J → E) (h : ℝ) {a b : Modes J E L}

theorem Controlled.summable (ha : Controlled a) :
    Summable fun k : L => wave θ h k (mode a k) := by
  obtain ⟨B,hB,hB',hb⟩ := ha
  exact Summable.of_norm_bounded hB fun k => wave_norm_le θ h k (hB' k) (hb k)

theorem Controlled.norm_le (ha : Controlled a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : ℝ → J → E, ∀ h : ℝ, ‖quant θ h a‖ ≤ B := by
  obtain ⟨B,hB,hB',hb⟩ := ha
  refine ⟨∑' k, B k,tsum_nonneg hB',fun θ h => ?_⟩
  have he : ∀ k, ‖wave θ h k (mode a k)‖ ≤ B k := fun k => wave_norm_le θ h k (hB' k) (hb k)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hB
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum he hB)

theorem Controlled.remainder (ha : Controlled a) : Remainder 0 (fun h => quant θ h a) := by
  obtain ⟨B,hB,hb⟩ := ha.norm_le
  exact ⟨B,hB,Eventually.of_forall fun h => by simpa only [pow_zero,mul_one] using hb θ h⟩

theorem Controlled.linear (ha : Controlled a) (hb : Controlled b) :
    quant θ h (a+b) = quant θ h a + quant θ h b := by
  rw [quant,quant,quant,← (ha.summable θ h).tsum_add (hb.summable θ h)]
  exact tsum_congr fun k => wave_add θ h k (ha.bounded k) (hb.bounded k)

theorem Controlled.homogeneous (ha : Controlled a) (z : ℂ) :
    quant θ h (z • a) = z • quant θ h a := by
  have hs := ((ha.summable θ h).hasSum.const_smul z).tsum_eq
  exact (tsum_congr fun k => wave_smul θ h k z (ha.bounded k)).trans hs

theorem Controlled.entry (ha : Controlled a) (j : J) (n k : L) :
    inner ℂ (e j (n+k)) ((quant θ h a) (e j n)) = a j (mid θ h k j n) k := by
  classical
  have hv := (ha.summable θ h).hasSum.mapL (ContinuousLinearMap.apply ℂ _ (e j n))
  have he := hv.mapL (innerSL ℂ (e j (n+k)))
  have he' : (∑' l, inner ℂ (e j (n+k)) ((wave θ h l (mode a l)) (e j n))) =
    inner ℂ (e j (n+k)) ((quant θ h a) (e j n)) := he.tsum_eq
  rw [← he',tsum_eq_single k]
  · rw [wave_apply _ _ _ (ha.bounded k),inner_smul_right,
      inner_self_eq_norm_sq_to_K,e_norm]
    simp [mode]
  intro l hl
  rw [wave_apply _ _ _ (ha.bounded l),inner_smul_right,inner_e,e_apply]
  simp [Ne.symm hl]

theorem Controlled.adjoint (ha : Controlled a) :
    star (quant θ h a) = quant θ h (adj a) := by
  erw [quant,tsum_star,← (Equiv.neg L).tsum_eq,quant]
  refine tsum_congr fun k => ?_
  change star (wave θ h (-k) (mode a (-k))) = _
  rw [wave_star θ h (-k) (ha.bounded (-k)),neg_neg]
  rfl

theorem Controlled.finset {ι : Type*} (s : Finset ι) {a : ι → Modes J E L}
    (ha : ∀ i ∈ s, Controlled (a i)) :
    quant θ h (∑ i ∈ s, a i) = ∑ i ∈ s, quant θ h (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,quant_zero]
  | @insert i s hi ih =>
    have hh : ∀ j ∈ s, Controlled (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      (ha i (Finset.mem_insert_self _ _)).linear θ h (Controlled.sum s hh),ih hh]

end
end BerryTabor.Toroidal.RapidModes
