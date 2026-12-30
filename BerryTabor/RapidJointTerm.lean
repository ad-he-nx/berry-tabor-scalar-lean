module

public import BerryTabor.RapidJoint
public import BerryTabor.RareRapidDomination

@[expose] public section


/-! # Summability of all mixed derivatives of a Weyl coefficient -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology Symbol
open scoped ContDiff

variable {E J Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
    {L : Submodule ℤ E} {a b : Z → Y → Modes J E L}

namespace Joint

omit [NormedSpace ℝ E] in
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

def kernel (a b : Z → Y → Modes J E L) (i : ℕ) (j : J) (k l : L) (z : Z) :=
  slice (fun y => term (mode (a z y) k) (mode (b z y) l) (k:E) (l:E) i) j

theorem dominated (ha : Joint a) (hb : Joint b) (i n N : ℕ) (j : J) (p : Z × Y × E) :
    ∃ C : L × L → ℝ, Summable C ∧ (∀ t, 0 ≤ C t) ∧ ∀ᶠ q in 𝓝 p, ∀ k l : L,
      ‖iteratedFDeriv ℝ n (kernel a b i j k l q.1) q.2‖ * (1+‖k+l‖)^N ≤ C (k,l) := by
  obtain ⟨A,hA,hA',ha'⟩ := ha.envelopes j (n+i) (i+N) p
  obtain ⟨B,hB,hB',hb'⟩ := hb.envelopes j (n+i) (i+N) p
  let c := ‖(i.factorial:ℝ)⁻¹‖
  refine ⟨fun t => c * (binomial n * (A t.1 * B t.2)),
    ((hA.mul_of_nonneg hB hA' hB').mul_left _).mul_left _,
    fun t => mul_nonneg (norm_nonneg _) (mul_nonneg (binomial_nonneg _)
      (mul_nonneg (hA' _) (hB' _))),?_⟩

  filter_upwards [ha',hb'] with q hq hr
  intro k l
  obtain ⟨hs,hd⟩ := interaction_at n i (hq k) (hr l) (k:E) (l:E)
  change ‖iteratedFDeriv ℝ n ((i.factorial:ℝ)⁻¹ • (slice (fun y =>
    interaction i (mode (a q.1 y) k) (mode (b q.1 y) l) (k:E) (l:E) 0) j)) q.2‖ * _ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)).contDiffAt,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (absorb (binomial_nonneg n) (hA' k) (hB' l) i N hd)
    (norm_nonneg _)

theorem normal (ha : Joint a) (hb : Joint b) (i : ℕ) (j : J) (m : L)
    (hs : ∀ k l, Cube.Family (kernel a b i j k l)) :
    Normal (fun k => kernel a b i j k (m-k)) where
  family k := hs k _
  bound n p := by
    obtain ⟨B,hB,_,hb⟩ := ha.dominated hb i n 0 j p
    let u : L → L × L := fun k => (k,m-k)
    have hu : Function.Injective u := fun _ _ h => congrArg Prod.fst h
    refine ⟨_,hB.comp_injective hu,?_⟩
    filter_upwards [hb] with q hq
    intro k
    simpa only [pow_zero,mul_one,Function.comp_apply,u] using hq k (m-k)

end Joint
end BerryTabor.Toroidal.RapidModes
