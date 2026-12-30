module

public import BerryTabor.UnityBroad

@[expose] public section


/-! # Angular and difference estimates for a same-order correction -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

namespace BroadEstimates
variable (ha : BroadEstimates a f r)

include ha


theorem uniform (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, UniformAt (symbolWeight r) n C (a h) := by
  obtain ⟨C,hC,hc⟩ := ha.derivative n
  obtain ⟨B,hB,hb⟩ := ha.derivative 0
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  apply Eventually.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  filter_upwards [ha.smooth,hc,hb] with h hs hc' hb' ξ
  refine ⟨hs ξ,?_,?_⟩
  · intro t
    obtain ⟨y,rfl⟩ := project_surjective d t
    have hu := hb' y ξ
    rw [spatialDerivative,norm_iteratedFDeriv_zero] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
      (symbolWeight_pos r ξ).le)
  · intro y
    exact (hc' y ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB)
      (symbolWeight_pos r ξ).le)

theorem angular : ∃ (p : Point d → ℝ) (C : ℝ), Temperate p ∧ 0 ≤ C ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, AngularBounds p C (a h) := by
  obtain ⟨C,hC,hc⟩ := ha.uniform (decayOrder d)
  refine ⟨_,C,symbolWeight_temperate d ha.positive.le,hC,?_⟩
  filter_upwards [hc] with h hh
  exact ⟨fun ξ => (hh ξ).1,fun ξ => (hh ξ).2.1,fun ξ => (hh ξ).2.2⟩

theorem difference (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    UniformAt (symbolWeight r) n (h*C) (a h - a 0) := by
  obtain ⟨C,hC,hc⟩ := ha.remainder n
  obtain ⟨B,hB,hb⟩ := ha.remainder 0
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [ha.smooth.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    hc,hb,self_mem_nhdsWithin] with h hs hc' hb' (hp : 0 < h) ξ
  have hz := ha.frozen.smooth 0 ξ
  refine ⟨(hs ξ).sub hz,?_,?_⟩
  · intro t
    obtain ⟨y,rfl⟩ := project_surjective d t
    have hu := hb' y ξ
    have hh : ContDiff ℝ 0 (a h ξ ∘ project) := (hs ξ).of_le (by simp)
    have h₀ : ContDiff ℝ 0 (a 0 ξ ∘ project) := hz.of_le (by simp)
    simp only [spatialDerivative,← Pi.sub_apply,← iteratedFDeriv_sub (i := 0) hh h₀,
      norm_iteratedFDeriv_zero] at hu
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (symbolWeight_pos r ξ).le) hp.le)
  · intro y
    change ‖iteratedFDeriv ℝ n ((a h ξ ∘ project) - (a 0 ξ ∘ project)) y‖ ≤ _
    rw [iteratedFDeriv_sub ((hs ξ).of_le (by simp)) (hz.of_le (by simp)),Pi.sub_apply,mul_assoc]
    exact (hc' y ξ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (symbolWeight_pos r ξ).le) hp.le)

end BroadEstimates
end BerryTabor.Toroidal.FourierLocal
