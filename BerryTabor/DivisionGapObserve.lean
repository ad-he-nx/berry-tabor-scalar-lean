module

public import BerryTabor.DivisionGapTail
public import BerryTabor.Setwise

@[expose] public section


/-! # The test deficit over the fixed Weyl interval -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

def observed (u v : ℝ) (p : Test) (X : Spectrum) (F : ℝ → ℝ) (ε : ℝ) :=
  ∫ y in Icc u v, 1 - unfoldedTest p X F ε y

theorem observed_eq (hu : u < v) (p : Test) (X : Spectrum) (F : ℝ → ℝ) (ε : ℝ) :
    observed u v p X F ε =
      (v-u) * (1 - Counting.W (intervalLaw F hu X ε) (Counting.coord p)) := by
  rw [observed,interval_functional,integral_sub (integrable_const (1:ℝ))
    ((unfoldedTest_cont _ _ _ _).integrableOn_Icc),mul_sub,mul_one,
    integral_uniformBand_eq hu,setIntegral_congr_set Ioo_ae_eq_Icc,
    setIntegral_const,Real.volume_real_Icc_of_le hu.le,smul_eq_mul,mul_one]

theorem observe_limit (hu : u < v)
    (hp : Tendsto (fun h => weylOrigin F hu (Z h) d h) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))
    (p : Test) :
    Tendsto (fun h => observed u v p (Z h) F (h^d)) (𝓝[>] (0:ℝ))
      (𝓝 ((v-u) * (1 - Real.exp (-p.mass)))) := by
  have he := Counting.of_weak hp p
  simp only [weylOrigin_eq,Poisson.functional] at he
  simp only [observed_eq hu]
  exact (tendsto_const_nhds.sub he).const_mul _

def clip (u v : ℝ) (s : Finset ℝ) (r : ℝ) :=
  volume.real (hit s r ∩ Icc u v)


theorem clip_integral (u v : ℝ) (s : Finset ℝ) (r : ℝ) :
    clip u v s r = ∫ y in Icc u v, (hit s r).indicator (1 : ℝ → ℝ) y := by
  rw [integral_indicator_one (measurable_hit _ _)]
  simp [clip,measureReal_def,Measure.restrict_apply (measurable_hit s r)]

theorem clip_le (u v : ℝ) (s : Finset ℝ) (r : ℝ) :
    clip u v s r ≤ length s r := measureReal_mono inter_subset_left (finite_hit s r)

theorem mem_values {X : Spectrum} : x ∈ values X F ↔ ∃ i, F (X.level i) = x := by
  simp [values]

theorem length_le {X : Spectrum} (hw : ∀ i, F (X.level i) ∈ Icc u v) (hr : 0 ≤ r) :
    length (values X F) r ≤ clip u v (values X F) r + r := by
  let U := hit (values X F) r ∩ Icc u v
  have he : hit (values X F) r ⊆ U ∪ Ioc (u-r) u := by
    intro z hz
    obtain ⟨x,hx,h₁,h₂⟩ := mem_hit.mp hz
    obtain ⟨i,rfl⟩ := mem_values.mp hx
    by_cases h : u ≤ z
    · exact Or.inl ⟨hz,h,h₂.trans (hw i).2⟩
    exact Or.inr ⟨by linarith [(hw i).1],(le_of_not_ge h)⟩
  have hf : volume U ≠ ∞ := measure_ne_top_of_subset inter_subset_left (finite_hit _ _)
  have hc := (measure_union_le (μ := volume) U (Ioc (u-r) u)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.lt_top,measure_Ioc_lt_top⟩)
  refine (measureReal_mono he hc.ne).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [Real.volume_real_Ioc_of_le (sub_le_self _ hr),sub_sub_cancel]
  rfl

end BerryTabor.Gap
