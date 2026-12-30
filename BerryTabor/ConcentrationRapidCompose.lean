module

public import BerryTabor.ConcentrationRapidSum
public import BerryTabor.RareRapidTaylor

@[expose] public section


/-!
# Composition of Weyl quantizations without truncating the modes

For each Taylor coefficient, collect all pairs in its output frequency.
The expansion then follows by summing the norm remainders over the
product lattice.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Topology Symbol
open scoped ComplexConjugate

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} (θ : ℝ → J → E)
    {a b : Modes J E L}

theorem compose_of_bounds (K : ℕ) (ha : Controlled a) (hb : Controlled b)
    (ht : ∀ i : ℕ, ∃ B : L × L → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ (k l : L) j x, ‖term (mode a k) (mode b l) (k:E) (l:E) i j x‖ ≤ B (k,l))
    (hr : ∃ B : L × L → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ h : ℝ, 0 < h → ∀ k l : L,
      ‖wave θ h k (mode a k) * wave θ h l (mode b l) -
        ∑ i ∈ Finset.range K, h^i • wave θ h (k+l)
          (term (mode a k) (mode b l) (k:E) (l:E) i)‖ ≤ B (k,l) * h^K) :
    Remainder K ((fun h => quant θ h a * quant θ h b) - expand θ K (productTerm a b)) := by
  obtain ⟨B,hB,hB',hb'⟩ := hr
  refine ⟨∑' p, B p,tsum_nonneg hB',?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  let w (i : ℕ) (p : L × L) := wave θ h (p.1+p.2)
    (term (mode a p.1) (mode b p.2) (p.1:E) (p.2:E) i)
  have hc (i : ℕ) : HasSum (w i) (quant θ h (productTerm a b i)) := by
    obtain ⟨A,hA,hA',ha'⟩ := ht i
    exact quant_pairs θ h (f := fun k l =>
      term (mode a k) (mode b l) (k:E) (l:E) i) hA hA' ha'
  have he : HasSum (fun p => ∑ i ∈ Finset.range K, h^i • w i p)
      (expand θ K (productTerm a b) h) :=
    hasSum_sum (s := Finset.range K) fun i _ => (hc i).const_smul (h^i)
  let err (p : L × L) := wave θ h p.1 (mode a p.1) * wave θ h p.2 (mode b p.2) -
    ∑ i ∈ Finset.range K, h^i • w i p
  have hh' : HasSum err (quant θ h a * quant θ h b - expand θ K (productTerm a b) h) :=
    (quant_mul_hasSum θ h ha hb).sub he
  have hw : ∀ p : L × L, ‖err p‖ ≤ B p * h^K := fun p => hb' h hh p.1 p.2
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw (hB.mul_right (h^K))
  rw [Pi.sub_apply,← hh'.tsum_eq,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hw (hB.mul_right _))

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem compose (K : ℕ) (ha : RapidModes a) (hb : RapidModes b) :
    Remainder K ((fun h => quant θ h a * quant θ h b) - expand θ K (productTerm a b)) := by
  apply compose_of_bounds θ K ha.controlled hb.controlled (ha.term_bound hb)
  obtain ⟨C,hC,hC',hc⟩ := ha.pointwise_bound hb K
  refine ⟨C,hC,hC',fun h hh k l => ?_⟩
  have hf := ha.controlled.bounded k
  have hg := hb.controlled.bounded l
  have ht (i : ℕ) : Bounded (term (mode a k) (mode b l) (k:E) (l:E) i) := by
    obtain ⟨B,_,_,ht⟩ := ha.term_bound hb i
    exact ⟨B (k,l),ht k l⟩
  have hm : Bounded (convolution (mode a k) (mode b l) k l h) := hf.product hg _ _
  rw [wave_mul θ h k l hf hg]
  erw [wave_sub_sum θ h (k+l) (Finset.range K) (fun i => h^i)
    (term (mode a k) (mode b l) (k:E) (l:E)) hm ht ⟨_,hc h hh k l⟩]
  exact wave_norm_le θ h (k+l) (mul_nonneg (hC' _) (pow_nonneg hh.le _)) (hc h hh k l)

end BerryTabor.Toroidal.RapidModes
