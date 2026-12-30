module

public import BerryTabor.RareRapidDomination
public import BerryTabor.RareWaveOperator

@[expose] public section


/-!
# Summable operator Taylor error for all the pairs of modes

The common majorant is independent of every lattice shift and every
positive semiclassical parameter.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    {a b : Modes J E L}

theorem pointwise_bound (ha : RapidModes a) (hb : RapidModes b) (K : ℕ) :
    ∃ B : L × L → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧ ∀ h : ℝ, 0 < h → ∀ (k l : L) j x,
      ‖convolution (mode a k) (mode b l) k l h j x -
        ∑ i ∈ Finset.range K, h^i • term (mode a k) (mode b l) k l i j x‖ ≤ B (k,l) * h^K := by
  obtain ⟨C,hC,hC',hc⟩ := ha.interaction_dominated hb K 0 0
  simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at hc
  cases K with
  | zero =>
    exact ⟨C,hC,hC',fun h _ k l j x => by simpa [interaction] using hc k l h j x⟩
  | succ n =>
    refine ⟨fun p => C p / (n.factorial:ℝ),hC.div_const _,
      fun p => div_nonneg (hC' p) (by positivity),fun h hh k l j x => ?_⟩
    have hf := ha.good k
    have hg := hb.good l
    have hs : ContDiff ℝ ((n : ℕ∞ω) + 1)
        (fun s => convolution (mode a k) (mode b l) k l s j x) :=
      (hf.convolution_smooth hg k l j x).of_le (by simp)
    rw [← hf.polynomial_eq hg k l n hh j x]
    have hbound (t : ℝ) (ht : t ∈ Icc 0 h) :
        ‖iteratedDerivWithin (n+1)
          (fun s => convolution (mode a k) (mode b l) k l s j x) (Icc 0 h) t‖ ≤ C (k,l) := by
      rw [hf.interaction_within hg k l j x _ hh ht]
      exact hc k l t j x
    have ht := taylor_mean_remainder_bound hs.contDiffOn
      (right_mem_Icc.mpr hh.le) hbound
    rw [sub_zero] at ht
    rw [div_mul_eq_mul_div]
    exact ht

theorem remainder_bound [Fintype J] (ha : RapidModes a) (hb : RapidModes b) (K : ℕ) :
    ∃ B : L × L → ℝ, Summable B ∧ (∀ p, 0 ≤ B p) ∧ ∀ (θ : ℝ → J → E) (h : ℝ), 0 < h →
      ∀ k l : L, ‖wave θ h k (mode a k) * wave θ h l (mode b l) -
        ∑ i ∈ Finset.range K, h^i • wave θ h (k+l)
          (term (mode a k) (mode b l) (k:E) (l:E) i)‖ ≤ B (k,l) * h^K := by
  obtain ⟨C,hC,hC',hc⟩ := ha.pointwise_bound hb K
  refine ⟨C,hC,hC',fun θ h hh k l => ?_⟩
  have hf := ha.good k
  have hg := hb.good l
  have hm : Bounded (convolution (mode a k) (mode b l) k l h) :=
    hf.bounded.product hg.bounded _ _
  rw [wave_mul θ h k l hf.bounded hg.bounded]
  erw [wave_sub_sum θ h (k+l) (Finset.range K) (fun i => h^i)
    (term (mode a k) (mode b l) (k:E) (l:E)) hm
    (fun i => (hf.term_good hg _ _ i).bounded) ⟨_,hc h hh k l⟩]
  exact wave_norm_le θ h (k+l) (mul_nonneg (hC' _) (pow_nonneg hh.le _)) (hc h hh k l)

end BerryTabor.Toroidal.RapidModes
