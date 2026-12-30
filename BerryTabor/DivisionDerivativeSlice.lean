module

public import BerryTabor.DivisionDerivativeAverage

@[expose] public section


/-! # Symbol uniformity in the auxiliary Fourier variable -/
noncomputable section
namespace BerryTabor.Canonical.Division.Temp
open Stationary MeasureTheory Set Topology Filter Function
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V F : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : V × E d → F}


theorem sliced_estimate (hu : HasTemperateGrowth u) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i ≤ n, ∀ t,
      ‖iteratedFDeriv ℝ i (fun x => u (x,t)) 0‖ ≤ C * (1 + ‖t‖)^k := by
  induction n generalizing F with
  | zero =>
    obtain ⟨k,C,hc,he⟩ := hu.norm_iteratedFDeriv_le_uniform 0
    refine ⟨k,C,hc,?_⟩
    intro i hi t
    have hh := he 0 le_rfl (0,t)
    obtain rfl : i = 0 := by omega
    simpa [norm_iteratedFDeriv_zero,Prod.norm_def] using hh
  | succ n ih =>
    obtain ⟨k,C,hc,he⟩ := hu.norm_iteratedFDeriv_le_uniform 0
    obtain ⟨l,D,hd,hh⟩ := ih (growth_dx hu)
    refine ⟨k+l,C+D,by positivity,?_⟩
    rintro (_|i) hi t
    · have h : ‖iteratedFDeriv ℝ 0 (fun x => u (x,t)) 0‖ ≤ C * (1 + ‖t‖)^k := by
        simpa [norm_iteratedFDeriv_zero,Prod.norm_def] using he 0 le_rfl (0,t)
      exact h.trans (mul_le_mul (le_add_of_nonneg_right hd)
        (pow_le_pow_right₀ (by simp) (Nat.le_add_right k l)) (by positivity) (by positivity))
    rw [← norm_iteratedFDeriv_fderiv,sliced hu]
    exact (hh i (Nat.le_of_succ_le_succ hi) t).trans
      (mul_le_mul (le_add_of_nonneg_left hc)
        (pow_le_pow_right₀ (by simp) (Nat.le_add_left l k)) (by positivity) (by positivity))

end BerryTabor.Canonical.Division.Temp
