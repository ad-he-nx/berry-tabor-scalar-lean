module

public import BerryTabor.UnityBlending

@[expose] public section


/-! # Spatial derivative estimates for a blended extension -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

open Stationary
variable {q : ℝ → E d → E d → ℂ} {O V : Set (E d)} {o : Point d}

namespace EuclideanEstimates

namespace Frame

variable (W : Frame V O o)


theorem lift_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Point d → ℂ) (D : ℝ), ContDiff ℝ ∞ u →
      (∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j u y‖ ≤ D) →
      ∀ y, ‖iteratedFDeriv ℝ n (W.lift u) y‖ ≤ B * D := by
  let m := fun y => (W.mask y : ℂ)
  have hc : HasCompactSupport m := W.compact.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp W.smooth
  choose C hC using fun j => (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hs.continuous_iteratedFDeriv (by simp))
  have hcp (j) := (norm_nonneg _).trans (hC j 0)
  let A (i) := (n.choose i : ℝ) * C i
  have ha (i) : 0 ≤ A i := mul_nonneg (by positivity) (hcp _)
  let B := ∑ i ∈ Finset.range (n+1), A i
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => ha _
  refine ⟨1+B*2,by positivity,?_⟩
  intro u D hu hd y
  let v := fun _ : Point d => u W.center
  have he := hd 0 (Nat.zero_le _) W.center
  rw [norm_iteratedFDeriv_zero] at he
  have hp := (norm_nonneg _).trans he
  have h₀ (j) (z) : ‖iteratedFDeriv ℝ j v z‖ ≤ D := by
    by_cases hj : j = 0
    · rw [hj,norm_iteratedFDeriv_zero]
      exact he
    rw [iteratedFDeriv_const_of_ne hj,Pi.zero_apply,norm_zero]
    exact hp
  have hv : ContDiff ℝ ∞ v := contDiff_const
  have hh (j) (hj : j ≤ n) (z) : ‖iteratedFDeriv ℝ j (u-v) z‖ ≤ 2*D := by
    rw [iteratedFDeriv_sub (hu.of_le (by simp)) (hv.of_le (by simp)),Pi.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hd j hj z) (h₀ j z))
  obtain ⟨t,ht⟩ := W.translate y
  have hz : W.lift u =ᶠ[𝓝 y] fun z => W.blend u (z+t) := ht.mono fun _ h => h u
  rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_comp_add_right]
  let z := y+t
  have hm : ContDiff ℝ ∞ (fun w => m w * (u-v) w) := hs.mul (hu.sub hv)
  change ‖iteratedFDeriv ℝ n (v + (fun w => m w * (u-v) w)) z‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hv.of_le (by simp)).contDiffAt)
    ((hm.of_le (by simp)).contDiffAt),add_mul,one_mul,mul_assoc]
  apply (norm_add_le _ _).trans
  refine add_le_add (h₀ _ _) ((norm_iteratedFDeriv_mul_le hs (hu.sub hv) z (by simp)).trans ?_)
  rw [show B = ∑ i ∈ Finset.range (n+1), A i from rfl,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC i z) (Nat.cast_nonneg _))
    (hh _ (Nat.sub_le n i) z) (norm_nonneg _) (ha _)

end Frame
end EuclideanEstimates
end BerryTabor.Toroidal.FourierLocal
