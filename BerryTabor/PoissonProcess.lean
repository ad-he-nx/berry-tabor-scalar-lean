module

public import BerryTabor.PoissonCell
public import BerryTabor.Weak
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section


/-! # The Poisson process on the whole line and its Laplace functional -/
noncomputable section
namespace BerryTabor.Poisson
open MeasureTheory Set Filter Topology

abbrev Draw := ℤ → Cell
def law : ProbabilityMeasure Draw :=
  ⟨Measure.infinitePi (fun _ : ℤ => cellLaw), inferInstance⟩

abbrev Labels (ω : Draw) := Σ k : ℤ, Fin (ω k).1
def location (ω : Draw) (z : Labels ω) : ℝ := ((ω z.1).2 z.2 : ℝ) + z.1

theorem finite_cells (R : ℝ) :
    ∃ s : Finset ℤ, ∀ k ∉ s, ∀ x : unitInterval, R < |(x : ℝ) + k| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R+1)
  refine ⟨Finset.Icc (-(n:ℤ)) n, fun k hk x => ?_⟩
  rw [Finset.mem_Icc, not_and_or] at hk
  rcases hk with h | h
  · have hh : (k : ℝ) < -(n:ℝ) := by exact_mod_cast lt_of_not_ge h
    linarith [neg_le_abs ((x:ℝ) + k), x.property.2]
  · have hh : (n : ℝ) < (k:ℝ) := by exact_mod_cast lt_of_not_ge h
    linarith [le_abs_self ((x:ℝ) + k), x.property.1]

def atoms (ω : Draw) (s : Finset ℤ) : Finset (Labels ω) :=
  s.sigma fun _ => Finset.univ

lemma localFin (ω : Draw) : LocallyFinite (location ω) := by
  intro R
  obtain ⟨s,hs⟩ := finite_cells R
  refine ⟨atoms ω s, fun z hz => hs z.1 ?_ ((ω z.1).2 z.2)⟩
  simpa [atoms] using hz

def process (ω : Draw) := Counting.ofPoints (location ω) (localFin ω)

lemma localize (p : Test) : ∃ s : Finset ℤ, ∀ k ∉ s, ∀ x : unitInterval,
    p.factor ((x : ℝ) + k) = 1 := by
  obtain ⟨R,_,hR⟩ := p.exists_radius
  obtain ⟨s,hs⟩ := finite_cells R
  exact ⟨s,fun k hk x => hR _ (hs k hk x)⟩


theorem process_lap (p : Test) {s : Finset ℤ}
    (hs : ∀ k ∉ s, ∀ x : unitInterval, p.factor ((x : ℝ) + k) = 1) (ω : Draw) :
    (process ω).lap p = ∏ k ∈ s, value p k (ω k) := by
  have he (z : Labels ω) (hz : z ∉ atoms ω s) : p.f (location ω z) = 0 := by
    have hh := hs z.1 (by simpa [atoms] using hz) ((ω z.1).2 z.2)
    apply neg_eq_zero.mp
    apply Real.exp_injective
    rw [Real.exp_zero]
    exact hh
  rw [Counting.lap, process, Counting.eval_points, tsum_eq_sum he,
    ← Finset.sum_neg_distrib, Real.exp_sum, atoms, Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  exact Fin.prod_univ_eq_prod_range (fun i => p.factor (((ω k).2 i : ℝ) + k)) _

theorem process_continuous : Continuous process := by
  apply Counting.continuous_iff_lap.mpr
  intro p
  obtain ⟨s,hs⟩ := localize p
  simp_rw [process_lap p hs]
  exact continuous_finsetProd _ fun k _ => (value_cont p k).comp (continuous_apply k)

/-- The unit intensity Poisson law on locally finite counting measures. -/
def unitLaw := law.map process

theorem functional (p : Test) : Counting.W unitLaw (Counting.coord p) = p.poisson := by
  obtain ⟨s,hs⟩ := localize p
  have hm : p.mass = ∑ k ∈ s, cellMass p k := by
    apply (cellMass_sum p).unique (hasSum_sum_of_ne_finset_zero _)
    intro k hk
    simp [cellMass, hs k hk]
  change (∫ m, m.lap p ∂(law.map process : Measure Counting)) = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map process_continuous.measurable.aemeasurable
    (Counting.continuous_lap p).aestronglyMeasurable]
  simp_rw [process_lap p hs]
  rw [show (law : Measure Draw) = Measure.infinitePi (fun _ : ℤ => cellLaw) from rfl,
    integral_independent cellLaw (value p) (fun k => (value_cont p k).measurable) s]
  simp_rw [cell_average, Test.poisson, hm, ← Finset.sum_neg_distrib, Real.exp_sum]

theorem law_inner : (law : Measure Draw).InnerRegular := by
  constructor
  intro s hs r hr
  obtain ⟨K,hK,hh,hlt⟩ :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite (law : Measure Draw) hs r hr
  exact ⟨K,hK,hh.1,hlt⟩

end BerryTabor.Poisson
