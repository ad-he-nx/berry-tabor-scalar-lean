module

public import BerryTabor.PlaneComplete
public import BerryTabor.DivisionJet
public import Mathlib.Analysis.Distribution.TemperateGrowth

@[expose] public section


/-! # Local domination of polynomial growth against a Schwartz amplitude -/
noncomputable section
namespace BerryTabor.Canonical.Division.Temp
open Stationary MeasureTheory Set Topology Filter Function
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V F : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : V × E d → F}

theorem growth_deriv (hu : HasTemperateGrowth u) :
    HasTemperateGrowth (fderiv ℝ u) := by
  refine ⟨hu.1.fderiv_right (by simp),fun n => ?_⟩
  obtain ⟨k,C,hc⟩ := hu.2 (n+1)
  exact ⟨k,C,fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hc x⟩

def dx (u : V × E d → F) := (ContinuousLinearMap.inl ℝ V (E d)).precomp F ∘ fderiv ℝ u

theorem growth_dx (hu : HasTemperateGrowth u) : HasTemperateGrowth (dx u) :=
  ContinuousLinearMap.hasTemperateGrowth _ |>.comp (growth_deriv hu)

omit [NormedSpace ℝ V] in
theorem weighted (f : Amp d) (k : ℕ) {K : Set V} (hk : IsCompact K) :
    ∃ B : E d → ℝ, Integrable B ∧ ∀ t y, y ∈ K →
      ‖f t‖ * (1 + ‖(y,t)‖)^k ≤ B t := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => y) K from continuousOn_id)
  let A := 2 + |M|
  have ha : 0 ≤ A := by unfold A; positivity
  have hi := (f.integrable.norm.add (f.integrable_pow_mul volume k)).mul_const (A^k)
  refine ⟨_,hi,fun t y hy => ?_⟩
  change _ ≤ (‖f t‖ + ‖t‖ ^ k * ‖f t‖) * A^k
  have hy' : ‖y‖ ≤ |M| := (hM y hy).trans (le_abs_self _)
  rw [Prod.norm_def]
  by_cases ht : ‖t‖ ≤ 1
  · have hs : 1 + max ‖y‖ ‖t‖ ≤ A := by
      unfold A
      rcases le_total ‖y‖ ‖t‖ with h|h
      · rw [max_eq_right h]; linarith [abs_nonneg M]
      · rw [max_eq_left h]; linarith
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_left₀ (by positivity) hs k) (by positivity) (by positivity)
  have hs : 1 + max ‖y‖ ‖t‖ ≤ A * ‖t‖ := by
    unfold A
    have hu := mul_le_mul_of_nonneg_left (le_of_not_ge ht) (abs_nonneg M)
    rcases le_total ‖y‖ ‖t‖ with h|h
    · rw [max_eq_right h]; linarith [abs_nonneg M]
    · rw [max_eq_left h]; linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs k)
    (norm_nonneg (f t))).trans ?_
  rw [mul_pow,add_mul]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end BerryTabor.Canonical.Division.Temp
