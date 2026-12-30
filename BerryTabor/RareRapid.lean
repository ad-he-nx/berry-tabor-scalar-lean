module

public import BerryTabor.RareRapidCore
public import BerryTabor.RareRapidBounds
public import BerryTabor.ConcentrationWave

@[expose] public section


/-!
# Rapid decay is preserved by the cutoff homological solve

Each derivative cost is absorbed into a stronger input weight, separately
for every summand of the Leibniz rule.
-/

open Filter Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol Homological

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {a : Modes J E L} {freq : J → E → E}

theorem adj (ha : RapidModes a) : RapidModes (Toroidal.adj a) where
  good k := by
    refine ⟨fun j => ?_,fun j => ?_⟩
    · exact Complex.conjCLE.contDiff.comp ((ha.good (-k)).smooth j)
    exact ((ha.good (-k)).compact j).comp_left (g := conj) (map_zero _)
  decay n N := by
    obtain ⟨C,hC,hc⟩ := ha.decay n N
    refine ⟨C,hC,fun j x k => ?_⟩
    change ‖iteratedFDeriv ℝ n (Complex.conjLIE ∘ mode a (-k) j) x‖ * _ ≤ _
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    simpa only [norm_neg] using hc j x (-k)

theorem weighted (ha : RapidModes a) (F : L → J → E → ℝ)
    (hs : ∀ k j, ContDiff ℝ ∞ (F k j))
    (p : ℕ → ℕ)
    (hb : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k j x,
      ‖iteratedFDeriv ℝ i (F k j) x‖ ≤ C * (1+‖k‖)^(p i)) :
    RapidModes (fun j x (k : L) => F k j x • a j x k) where
  good k := by
    exact ⟨fun j => (hs k j).smul ((ha.good k).smooth j),
      fun j => ((ha.good k).compact j).smul_left (f := F k j)⟩
  decay n N := by
    choose C hC hc using hb
    choose D hD hd using fun i => ha.decay (n-i) (p i + N)
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * D i,
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hD i),fun j x k => ?_⟩
    have hm := norm_iteratedFDeriv_smul_le (hs k j)
      ((ha.good k).smooth j) x (by simp : (n : ℕ∞ω) ≤ ∞)
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1+‖k‖)^N)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hd i j x k
    rw [pow_add] at h
    calc
      _ ≤ (n.choose i : ℝ) * (C i * (1+‖k‖)^(p i)) *
          ‖iteratedFDeriv ℝ (n-i) (mode a k j) x‖ * (1+‖k‖)^N := by
        gcongr
        exact hc i k j x
      _ = (n.choose i : ℝ) * C i * (‖iteratedFDeriv ℝ (n-i) (mode a k j) x‖ *
          ((1+‖k‖)^(p i) * (1+‖k‖)^N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) (hC i))

theorem multiplier [Fintype J] (ha : RapidModes a)
    (hs : ∀ j, ContDiff ℝ ∞ (freq j)) (hc : ∀ j, HasCompactSupport (freq j))
    (δ : ℝ) (τ : ℕ) : RapidModes (Symbol.multiplier freq δ τ a) := by
  have he : Symbol.multiplier freq δ τ a =
      fun j x k => factor freq δ τ k j x • a j x k := by
    funext j x k
    exact solve _ _ _ _ _
  rw [he]
  exact ha.weighted _ (factor_smooth hs δ τ) (fun n => τ+(τ+1)*n)
    (factor_bound hs hc δ τ)

end BerryTabor.Toroidal.RapidModes
