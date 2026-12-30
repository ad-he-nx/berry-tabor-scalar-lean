module

public import BerryTabor.StationaryFamilyTopology
public import BerryTabor.MatchingWaveTorus
public import BerryTabor.ConcentrationRapidDecay

@[expose] public section


/-!
# A uniform summable frequency bound for compact Schwartz families

Compactness bounds the two Fourier-side seminorms needed for
polynomial decay. Restriction to the integer lattice costs one
power more than its rank.
-/

open Filter Topology MeasureTheory Set
open scoped FourierTransform

noncomputable section

namespace BerryTabor.Stationary
open IntegralActions (lattice)

variable {m : ℕ}

theorem compact_fourier_weight (k : ℕ) {S : Set (Amp m)} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ S, ∀ x : E m, (1+‖x‖)^k * ‖𝓕 a x‖ ≤ B := by
  let s (j : ℕ) := SchwartzMap.seminorm ℝ j 0 (E := E m) (F := ℂ)
  have hc (j) : Continuous (s j) :=
    (schwartz_withSeminorms ℝ (E m) ℂ).continuous_seminorm (j,0)
  have hf : Continuous (fun a : Amp m => 𝓕 a) := FourierTransform.continuous_fourier
  obtain ⟨B,hB⟩ := hS.bddAbove_image (((hc 0).max (hc k)).comp hf).continuousOn
  refine ⟨2^k * max B 0,by positivity,fun a ha x => ?_⟩
  have hb : max (s 0 (𝓕 a)) (s k (𝓕 a)) ≤ max B 0 :=
    (hB (mem_image_of_mem _ ha)).trans (le_max_left _ _)
  rcases le_total ‖x‖ 1 with hx|hx
  · have hh : 1 + ‖x‖ ≤ 2 := by linarith
    have hu : ‖𝓕 a x‖ ≤ max B 0 :=
      (SchwartzMap.norm_le_seminorm ℝ (𝓕 a) x).trans ((le_max_left _ _).trans hb)
    gcongr
  · have hh : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hu : ‖x‖^k * ‖𝓕 a x‖ ≤ max B 0 :=
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 a) k x).trans ((le_max_right _ _).trans hb)
    calc
      _ ≤ (2 * ‖x‖)^k * ‖𝓕 a x‖ := by gcongr
      _ = 2^k * (‖x‖^k * ‖𝓕 a x‖) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := by gcongr

theorem frequency_bound (k : ℕ) {S : Set (Amp m)} (hS : IsCompact S) :
    ∃ B : Rare.Box.Label m → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧ ∀ a ∈ S, ∀ w,
      (1+‖Toroidal.integerAction m w‖)^k * ‖𝓕 a (Toroidal.integerAction m w)‖ ≤ B w := by
  let p := Module.finrank ℤ (lattice m) + 1
  obtain ⟨B,hB,hb⟩ := compact_fourier_weight (k+p) hS
  have hs : Summable (fun n : lattice m => ((1+‖n‖)^p)⁻¹) :=
    Toroidal.RapidModes.summable_weight _ (Nat.lt_succ_self _)
  refine ⟨fun w => B * ((1+‖Toroidal.integerAction m w‖)^p)⁻¹,
    (Toroidal.integerAction m).summable_iff.mpr (hs.mul_left B),fun w => by positivity,
    fun a ha w => ?_⟩
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
  exact hb a ha (Toroidal.integerAction m w)

end BerryTabor.Stationary
