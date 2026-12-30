module

public import BerryTabor.DivisionDerivativeWave
public import BerryTabor.DivisionMomentCap

@[expose] public section


/-! # A uniform loss for modulation and Schwartz averaging -/
noncomputable section
namespace BerryTabor.Canonical.Division.Sample
open Stationary MeasureTheory Set Topology Filter Function
open Toroidal Toroidal.FourierLocal IntegralActions
open Rare.Box renaming Point → VecP
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n k : ℕ} {r h : ℝ} {a : ℝ → E d × E d → ℂ}

open Transport.Plane

def modulated (u : VecP d × E d → ℂ) (z : VecP d × E d) := u z * phase z.2 z.1

theorem modulated_growth {u : VecP d × E d → ℂ} (hu : HasTemperateGrowth u) :
    HasTemperateGrowth (modulated u) := hu.mul phase_growth

theorem product_bound (d n k : ℕ) :
    ∃ (l : ℕ) (D : ℝ), 0 ≤ D ∧
      ∀ (u : VecP d → ℂ) (t : E d) (y : VecP d) (C : ℝ), 0 ≤ C →
      ContDiff ℝ ∞ u →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i u y‖ ≤ C * (1 + ‖t‖)^k) →
      ‖iteratedFDeriv ℝ n (fun z => u z * phase t z) y‖ ≤ D * C * (1 + ‖t‖)^l := by
  obtain ⟨l,D,hD,hh⟩ := wave_bound d n
  let S := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * D
  refine ⟨k+l,S,by unfold S; positivity,?_⟩
  intro u t y C hC hu he
  refine (norm_iteratedFDeriv_mul_le hu (phase_smooth t) y (by simp)).trans ?_
  unfold S
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (he i (by have := Finset.mem_range.mp hi; omega))
    (Nat.cast_nonneg _)) (hh (n-i) (Nat.sub_le _ _) t y) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring


def convolution (ρ : Cut (E d)) (u : VecP d × E d → ℂ) :=
  Temp.avg (𝓕 ρ.schwartz) (modulated u)

theorem convolution_bound (ρ : Cut (E d)) (n k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : VecP d × E d → ℂ), HasTemperateGrowth u →
      ∀ (y : VecP d) (C : ℝ), 0 ≤ C →
      (∀ t, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun z => u (z,t)) y‖ ≤ C * (1 + ‖t‖)^k) →
      ‖iteratedFDeriv ℝ n (convolution ρ u) y‖ ≤ B * C := by
  obtain ⟨l,D,hD,hh⟩ := product_bound d n k
  refine ⟨D * moment l 1 ρ.schwartz,mul_nonneg hD (moment_nonneg _ _ _),?_⟩
  intro u hu y C hC he
  have hi : Integrable fun t => ‖(𝓕 ρ.schwartz) t‖ * (D*C*(1+‖t‖)^l) := by
    simpa [mul_left_comm] using
      (Tail.moment_integrable l ρ.schwartz (h := 1) (by simp)).const_mul (D*C)
  refine (Temp.avg_estimate _ (modulated_growth hu) y hi (n := n) (fun t =>
    hh _ t y C hC (hu.1.comp (contDiff_id.prodMk contDiff_const)) (he t))).trans_eq ?_
  simp only [moment,one_smul,mul_left_comm _ (D*C),integral_const_mul]
  ring

end BerryTabor.Canonical.Division.Sample
