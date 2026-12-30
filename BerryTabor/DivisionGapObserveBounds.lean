module

public import BerryTabor.DivisionGapObserve
public import BerryTabor.DivisionGapTest

@[expose] public section


/-! # The test deficit bounds and is bounded by the covered length -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

variable {δ ε : ℝ} {p : Test} {X : Spectrum}

theorem close_level (hε : 0 < ε) (hp : ∀ x ∈ Icc 0 t, p.factor x = δ)
    (hy : y ∈ hit (values X F) (ε*t)) :
    unfoldedTest p X F ε y ≤ δ := by
  obtain ⟨x,hx,h₁,h₂⟩ := mem_hit.mp hy
  obtain ⟨i,rfl⟩ := mem_values.mp hx
  have he : (F (X.level i) - y)/ε ∈ Icc (0:ℝ) t :=
    ⟨div_nonneg (sub_nonneg.mpr h₂) hε.le,(div_le_iff₀ hε).mpr (by linarith)⟩
  refine le_trans (Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.subset_univ ({i} : Finset X.Label))
    (fun _ _ => (p.factor_mem _).1) (fun _ _ _ => (p.factor_mem _).2)) ?_
  rw [Finset.prod_singleton,hp _ he]

theorem far_levels (hε : 0 < ε) (hp : ∀ x ∉ Ioo 0 t, p.factor x = 1)
    (hy : y ∉ hit (values X F) (ε*t)) :
    unfoldedTest p X F ε y = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply hp
  intro hi
  have he := (div_lt_iff₀ hε).mp hi.2
  have hl := (lt_div_iff₀ hε).mp hi.1
  exact hy (mem_hit.mpr ⟨_,mem_values.mpr ⟨i,rfl⟩,by linarith,by linarith⟩)


theorem clip_lower (u v : ℝ) (X : Spectrum) (F : ℝ → ℝ)
    (hε : 0 < ε) (hp : ∀ x ∉ Ioo 0 t, p.factor x = 1) :
    observed u v p X F ε ≤ clip u v (values X F) (ε*t) := by
  rw [observed,clip_integral]
  refine integral_mono ((integrable_const _).sub
    ((unfoldedTest_cont _ _ _ _).integrableOn_Icc))
    ((integrable_const _).indicator (measurable_hit _ _)) (fun y => ?_)
  by_cases hy : y ∈ hit (values X F) (ε*t)
  · rw [indicator_of_mem hy,Pi.one_apply]
    exact sub_le_self _ (unfoldedTest_mem _ _ _ _ _).1
  rw [indicator_of_notMem hy,far_levels hε hp hy,sub_self]

theorem clip_upper (u v : ℝ) (X : Spectrum) (F : ℝ → ℝ)
    (hε : 0 < ε) (hp : ∀ x ∈ Icc 0 t, p.factor x = δ) :
    (1-δ)*clip u v (values X F) (ε*t) ≤ observed u v p X F ε := by
  rw [observed,clip_integral,← integral_const_mul]
  refine integral_mono (((integrable_const _).indicator (measurable_hit _ _)).const_mul _)
    ((integrable_const _).sub ((unfoldedTest_cont _ _ _ _).integrableOn_Icc)) (fun y => ?_)
  by_cases hy : y ∈ hit (values X F) (ε*t)
  · rw [indicator_of_mem hy,Pi.one_apply,mul_one]
    exact sub_le_sub_left (close_level hε hp hy) _
  rw [indicator_of_notMem hy,mul_zero]
  exact sub_nonneg.mpr (unfoldedTest_mem _ _ _ _ _).2

end BerryTabor.Gap
