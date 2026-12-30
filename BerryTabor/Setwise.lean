module

public import BerryTabor.IntervalTests
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section


/-! # From countably many interval observations to measurable subsets -/

noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

lemma integral_uniformBand_eq {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (b-a) * (∫ x, f x ∂uniformBand a b) = ∫ x in Ioo a b, f x := by
  rw [setIntegral_congr_set Ioo_ae_eq_Icc, uniformBand, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hab.le)), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hab).ne', one_mul]

lemma RationalLaw.openInterval {d : ℕ} {X : ℝ → Spectrum} {r : Profile}
    (H : RationalLaw d X r) (p : Test) (a b : ℚ) :
    Tendsto (fun h => ∫ e in Ioo (a : ℝ) b, physicalTest p (X h) (h^d) e)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e in Ioo (a : ℝ) b, r.laplace p e)) := by
  by_cases hab : a < b
  · have hh : (a : ℝ) < b := by exact_mod_cast hab
    have hh' := (H a b hab p).const_mul ((b : ℝ) - a)
    simpa only [integral_uniformBand_eq hh] using hh'
  · have hh : (b : ℝ) ≤ a := by exact_mod_cast le_of_not_gt hab
    simp [Ioo_eq_empty_of_le hh]

/-- Dynkin system argument. Uniform boundedness controls the countable
disjoint union despite having no spatial smoothness of the limiting density. -/
theorem tendsto_restrict_of_intervals {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ h, Integrable (f h) ν) (hg : Integrable g ν)
    (hu : ∀ h x, ‖f h x‖ ≤ 1)
    (ht : Tendsto (fun h => ∫ x, f h x ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, g x ∂ν)))
    (hi : ∀ a b : ℚ, Tendsto (fun h => ∫ x in Ioo (a : ℝ) b, f h x ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioo (a : ℝ) b, g x ∂ν))) :
    ∀ S : Set ℝ, MeasurableSet S →
      Tendsto (fun h => ∫ x in S, f h x ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in S, g x ∂ν)) := by
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => Tendsto (fun h => ∫ x in S, f h x ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in S, g x ∂ν)))
    Real.borel_eq_generateFrom_Ioo_rat Real.isPiSystem_Ioo_rat ?_ ?_ ?_ ?_
  · simp
  · intro S hS
    simp only [mem_iUnion, mem_singleton_iff] at hS
    obtain ⟨a,b,_,rfl⟩ := hS
    exact hi a b
  · intro S hS ih
    have e : ∀ u : ℝ → ℝ, Integrable u ν →
        (∫ x in Sᶜ, u x ∂ν) = (∫ x, u x ∂ν) - ∫ x in S, u x ∂ν :=
      fun u hu' => eq_sub_of_add_eq' (integral_add_compl hS hu')
    simp_rw [e g hg, fun h => e (f h) (hf h)]
    exact ht.sub ih
  · intro s hd hm ih
    have hs := (hasSum_integral_iUnion hm hd
      ((integrable_const (μ := ν) (1 : ℝ)).integrableOn)).summable
    simp_rw [integral_iUnion hm hd hg.integrableOn,
      fun h => integral_iUnion hm hd (hf h).integrableOn]
    refine tendsto_tsum_of_dominated_convergence hs ih (.of_forall fun h i => ?_)
    simpa using norm_setIntegral_le_of_norm_le_const (measure_lt_top ν (s i))
      (fun x _ => hu h x)

theorem RationalLaw.restricted {d : ℕ} {X : ℝ → Spectrum} {r : Profile}
    (H : RationalLaw d X r) (p : Test) (a b : ℚ) (S : Set ℝ) (hS : MeasurableSet S) :
    Tendsto (fun h => ∫ e in S, physicalTest p (X h) (h^d) e
      ∂volume.restrict (Ioo (a : ℝ) b))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ e in S, r.laplace p e ∂volume.restrict (Ioo (a : ℝ) b))) := by
  apply tendsto_restrict_of_intervals _ (r.integrable p _) _ (H.openInterval p a b) _ S hS
  · intro h
    exact integrable_unit (unfoldedTest_cont _ _ _ _).measurable (unfoldedTest_mem _ _ _ _)
  · intro h x
    have hu := unfoldedTest_mem p (X h) id (h^d) x
    rw [physicalTest, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact hu.2
  · intro c f
    simp only [Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioo]
    simpa only [Rat.cast_max, Rat.cast_min] using H.openInterval p (max c a) (min f b)

end BerryTabor
