module

public import BerryTabor.ConcentrationRapidDecay

@[expose] public section


/-!
# Grouping the absolutely convergent Weyl series

Collect all pairs of input modes with the same sum before quantization.
The grouping is justified by operator-norm summability and the
summability of each fiber in the scalar symbol.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Topology Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} (θ : ℝ → J → E) (h : ℝ)

theorem wave_tsum {ι : Type*} (q : L) {f : ι → J → E → ℂ}
    {B : ι → ℝ} (hs : Summable B) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i j x, ‖f i j x‖ ≤ B i) :
    wave θ h q (fun j x => ∑' i, f i j x) = ∑' i, wave θ h q (f i) := by
  have hw : Summable (fun i => wave θ h q (f i)) :=
    Summable.of_norm_bounded hs fun i => wave_norm_le θ h q (hB i) (hb i)
  have hc : Bounded (fun j x => ∑' i, f i j x) := by
    refine ⟨∑' i, B i,fun j x => ?_⟩
    have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hb i j x) hs
    exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum (fun i => hb i j x) hs)
  apply ext_basis
  intro j n
  have he : HasSum (fun i => (wave θ h q (f i)) (e j n))
      ((∑' i, wave θ h q (f i)) (e j n)) :=
    hw.hasSum.mapL (ContinuousLinearMap.apply ℂ _ (e j n))
  have hm := Summable.of_norm_bounded hs (fun i => hb i j (mid θ h q j n))
  rw [wave_apply θ h q hc,← he.tsum_eq,← (hm.hasSum.smul_const (e j (n+q))).tsum_eq]
  exact tsum_congr fun i => (wave_apply θ h q (f := f i) ⟨B i,hb i⟩ j n).symm

theorem quant_pairs {f : L → L → J → E → ℂ} {B : L × L → ℝ}
    (hs : Summable B) (hB : ∀ p, 0 ≤ B p) (hb : ∀ k l j x, ‖f k l j x‖ ≤ B (k,l)) :
    HasSum (fun p : L × L => wave θ h (p.1+p.2) (f p.1 p.2))
      (quant θ h (fun j x q => ∑' k, f k (q-k) j x)) := by
  let e : (L × L) ≃ (L × L) :=
    ⟨fun p => (p.2,p.1-p.2),fun p => (p.1+p.2,p.1),
      by rintro ⟨_,_⟩; simp [add_sub_cancel],by rintro ⟨_,_⟩; simp⟩
  let W (p : L × L) := wave θ h (p.1+p.2) (f p.1 p.2)
  have hw : Summable W := Summable.of_norm_bounded hs
    fun p => wave_norm_le θ h (p.1+p.2) (hB p) (hb p.1 p.2)
  apply hw.hasSum_iff.mpr
  erw [← e.tsum_eq W,(hw.comp_injective e.injective).tsum_prod,quant]
  refine tsum_congr fun q => ?_
  have hm : Summable (fun k : L => B (k,q-k)) :=
    (hs.comp_injective e.injective).prod_factor q
  exact (tsum_congr fun k : L => by
      change wave θ h (k + (q-k)) (f k (q-k)) = wave θ h q (f k (q-k))
      rw [add_sub_cancel]).trans
    (wave_tsum θ h q (f := fun k => f k (q-k)) hm
      (fun k => hB (k,q-k)) (fun k => hb k (q-k))).symm

theorem quant_mul_hasSum {a b : Modes J E L} (ha : Controlled a) (hb : Controlled b) :
    HasSum (fun p : L × L => wave θ h p.1 (mode a p.1) * wave θ h p.2 (mode b p.2))
      (quant θ h a * quant θ h b) := by
  apply (ha.summable θ h).hasSum.mul (hb.summable θ h).hasSum
  obtain ⟨A,hA,hA',ha⟩ := ha
  obtain ⟨B,hB,hB',hb⟩ := hb
  refine Summable.of_norm_bounded (hA.mul_of_nonneg hB hA' hB') fun p => ?_
  exact (norm_mul_le _ _).trans (mul_le_mul
    (wave_norm_le θ h p.1 (hA' _) (ha _)) (wave_norm_le θ h p.2 (hB' _) (hb _))
    (norm_nonneg _) (hA' _))

end BerryTabor.Toroidal.RapidModes
