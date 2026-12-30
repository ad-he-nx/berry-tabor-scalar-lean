module

public import BerryTabor.MatchingLocalFourierKernelIntegral

@[expose] public section


/-!
# Rapid Euclidean kernel tails

The estimate is uniform over compact families of momentum amplitudes
and costs only the supremum of the smooth position vector.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}


open IntegralActions (coord)
open Stationary (E Amp)
open scoped FourierTransform RealInnerProductSpace


theorem moment_bound {S : Set (Amp d)} (hs : IsCompact S) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ S, (∫ y, ‖y‖^N * ‖(𝓕 a) y‖) ≤ B := by
  let μ : Measure (E d) := volume
  let C := (2:ℝ) ^ μ.integrablePower *
    (∫ x, (1 + ‖x‖) ^ (- (μ.integrablePower : ℝ)) ∂μ)
  let b (a : Amp d) := C * (SchwartzMap.seminorm ℝ 0 0 (𝓕 a) +
    SchwartzMap.seminorm ℝ (N + μ.integrablePower) 0 (𝓕 a))
  have hc (j : ℕ) : Continuous (fun a : Amp d => SchwartzMap.seminorm ℝ j 0 (𝓕 a)) :=
    ((schwartz_withSeminorms ℝ (E d) ℂ).continuous_seminorm (j,0)).comp
      FourierTransform.continuous_fourier
  have hb : Continuous b := continuous_const.mul ((hc _).add (hc _))
  obtain ⟨B,hB⟩ := hs.bddAbove_image hb.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun a ha => ?_⟩
  have hu := (𝓕 a).integral_pow_mul_iteratedFDeriv_le ℝ μ N 0
  simp only [norm_iteratedFDeriv_zero] at hu
  exact hu.trans ((hB (mem_image_of_mem _ ha)).trans (le_max_left _ _))

theorem cutoff_tail {ρ : E d → ℝ} (hr : Continuous ρ) (hr' : HasCompactSupport ρ)
    (hb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) {r : ℝ} (hp : 0 < r)
    (he : ∀ y, ‖y‖ < r → ρ y = 1) {S : Set (Amp d)} (hs : IsCompact S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ S, ∀ u : C(Angle d,ℂ), ∀ x : E d, ∀ h : ℝ, 0 < h →
      ‖convolution a u x h -
        kernelIntegral a ρ (fun y => u (torus (x+y))) h‖ ≤ C*h^N*‖u‖ := by
  obtain ⟨B,hB,hu⟩ := moment_bound hs N
  refine ⟨B/r^N,by positivity,?_⟩
  intro a ha u x h hh
  have hc : Continuous (fun y => u (torus (x+y))) :=
    u.continuous.comp (torus_continuous.comp (continuous_const.add continuous_id))
  rw [kernelIntegral_eq a ρ _ hr hr' hc hh]
  let g (y : E d) := u (torus (x+h • y))
  let v (y : E d) := (𝓕 a) y * g y
  let w (y : E d) := (𝓕 a) y * ((ρ (h • y):ℂ) * g y)
  have hg : Continuous g := hc.comp (show Continuous (fun y : E d => h • y) by fun_prop)
  have hv : Integrable v := by
    refine ((𝓕 a).integrable.norm.mul_const ‖u‖).mono'
      ((𝓕 a).continuous.mul hg).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)
  have hw : Integrable w := by
    have hc' : Continuous w := by
      have := (𝓕 a).continuous
      unfold w
      fun_prop
    refine hv.mono hc'.aestronglyMeasurable (.of_forall fun y => ?_)
    unfold w v
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg (hb _).1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hb _).2)
      (norm_nonneg _)
  change ‖(∫ y, v y) - ∫ y, w y‖ ≤ _
  rw [← integral_sub hv hw]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := ((𝓕 a).integrable_pow_mul volume N).mul_const (h^N / r^N * ‖u‖)
  refine (integral_mono (hv.sub hw).norm hi ?_).trans ?_
  · intro y
    change ‖v y - w y‖ ≤ ‖y‖^N * ‖(𝓕 a) y‖ * (h^N / r^N * ‖u‖)
    by_cases hl : ‖h • y‖ < r
    · simp only [v,w,he _ hl,Complex.ofReal_one,one_mul,sub_self,norm_zero]
      positivity
    have hm : 1 ≤ ‖y‖^N * (h^N / r^N) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,← mul_pow,mul_comm]
      rw [norm_smul,Real.norm_of_nonneg hh.le] at hl
      exact pow_le_pow_left₀ hp.le (le_of_not_gt hl) _
    have ht : v y - w y = (1-ρ (h • y):ℝ) • v y := by
      unfold w v
      rw [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    rw [ht,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hb _).2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hb _).1)).trans ?_
    unfold v
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)).trans ?_
    exact (le_mul_of_one_le_left (by positivity) hm).trans_eq (by ring)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (hu a ha) (by positivity)).trans_eq (by ring)

end BerryTabor.Toroidal.FourierLocal
