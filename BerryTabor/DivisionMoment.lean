module

public import BerryTabor.DivisionModulation

@[expose] public section


/-!
# Frequency moments in the classical symbol remainder

The h-dependent moment controls both the high-frequency symbol tail
and bounded off-diagonal errors. Its value on any fixed cutoff stays
bounded when the rescaled modulation lies in a fixed compact set.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

def moment (k : ℕ) (h : ℝ) (u : Amp d) : ℝ :=
  ∫ t, ‖(𝓕 u) t‖ * (1 + ‖h • t‖)^k

theorem moment_nonneg (k : ℕ) (h : ℝ) (u : Amp d) : 0 ≤ moment k h u :=
  integral_nonneg fun _ => by positivity

theorem Cut.moment_bound (ρ : Cut (E d)) (k : ℕ) {K : Set (E d)} (hk : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s, h • s ∈ K →
      moment k h (ρ.wave s) ≤ B := by
  obtain ⟨B,hB,hb⟩ := Temp.weighted (𝓕 ρ.schwartz) k hk
  let G := fun t => 2^k * B t
  refine ⟨|∫ t, G t|,abs_nonneg _,fun h hh hl s hs => ?_⟩
  rw [moment,← integral_add_right_eq_self _ s]
  apply le_trans _ (le_abs_self _)
  apply integral_mono_of_nonneg (.of_forall fun _ => by positivity) (hB.const_mul _)
  filter_upwards with t
  rw [Cut.fourier_wave,add_sub_cancel_right]
  have hw : 1 + ‖h • (t+s)‖ ≤ 2 * (1 + ‖(h • s,t)‖) := by
    have hu : ‖h • t‖ ≤ ‖t‖ := by
      rw [norm_smul,Real.norm_of_nonneg hh.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hl
    have hy := norm_add_le (h • t) (h • s)
    rw [smul_add,Prod.norm_def]
    linarith [le_max_left ‖h • s‖ ‖t‖,le_max_right ‖h • s‖ ‖t‖]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw k)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb t _ hs) (by positivity)

end BerryTabor.Canonical.Transport.Plane
