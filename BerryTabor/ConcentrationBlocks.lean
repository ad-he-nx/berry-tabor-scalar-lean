module

public import BerryTabor.Concentration
public import BerryTabor.ConcentrationProduct

@[expose] public section


/-!
# Concentration after exposing a finite block

A block can be different at each scale. The separate background variable
models all the coordinates not exposed at that scale. The proof first
uses McDiarmid with the background fixed and then integrates the bound.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace BerryTabor

variable {Ω A B α : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure Ω}

section
variable {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, MeasurableSpace (U i)]

/-- The fluctuation after averaging the exposed coordinates only. -/
noncomputable def blockDeviation (laws : ∀ i, Measure (U i))
    (f : A × (∀ i, U i) → ℝ) (z : A × (∀ i, U i)) : ℝ :=
  f z - ∫ w, f (z.1, w) ∂Measure.pi laws

theorem measurable_blockDeviation (laws : ∀ i, Measure (U i))
    [∀ i, IsProbabilityMeasure (laws i)] {f : A × (∀ i, U i) → ℝ} (hf : Measurable f) :
    Measurable (blockDeviation laws f) :=
  hf.sub (hf.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)

/-- A bound for the fluctuation on the full product. The function, its
uniform bound, and the individual coordinate costs can depend on the
background. Only the bound V for the sum of squares needs to be uniform. -/
theorem mcdiarmid_background (bg : Measure A) [IsProbabilityMeasure bg]
    (laws : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (laws i)]
    {f : A × (∀ i, U i) → ℝ} {V t : ℝ} (hf : Measurable f)
    (hd : ∀ᵐ a ∂bg, ∃ (M : ℝ) (b : ι → ℝ≥0),
      (∀ z, |f (a, z)| ≤ M) ∧ BoundedDifferences (fun z => f (a, z)) b ∧
        (∑ i, (b i : ℝ)^2) ≤ V) (ht : 0 ≤ t) :
    (bg.prod (Measure.pi laws)) {z | t ≤ |blockDeviation laws f z|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t^2 / V)) := by
  have hs : MeasurableSet {z | t ≤ |blockDeviation laws f z|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_blockDeviation laws hf))
  rw [Measure.prod_apply hs]
  apply le_trans (b := ∫⁻ _ : A, ENNReal.ofReal (2 * Real.exp (-2 * t^2 / V)) ∂bg)
  · apply lintegral_mono_ae
    filter_upwards [hd] with a ha
    obtain ⟨M, b, hb, hdif, hsum⟩ := ha
    exact mcdiarmid_pi laws (hf.comp (measurable_const.prodMk measurable_id)) hb hdif hsum ht
  · simp

end

/-- A representation of a centered statistic as a function of its background
and one independent block of coordinates. The input space itself need not
literally be written as a product. -/
def HasIndependentBlock (μ : Measure Ω) (A B : Type*) [MeasurableSpace A] [MeasurableSpace B]
    (Y : Ω → ℝ) (V : ℝ) : Prop :=
  ∃ (n : ℕ) (bg : Measure A) (laws : Fin n → Measure B)
    (T : Ω → A × (Fin n → B)) (f : A × (Fin n → B) → ℝ),
    IsProbabilityMeasure bg ∧ (∀ i, IsProbabilityMeasure (laws i)) ∧
    MeasurePreserving T μ (bg.prod (Measure.pi laws)) ∧ Measurable f ∧
    (∀ᵐ a ∂bg, ∃ (M : ℝ) (b : Fin n → ℝ≥0),
      (∀ z, |f (a, z)| ≤ M) ∧ BoundedDifferences (fun z => f (a, z)) b ∧
        (∑ i, (b i : ℝ)^2) ≤ V) ∧
    Y =ᵐ[μ] blockDeviation laws f ∘ T

theorem HasIndependentBlock.measure_abs_ge {Y : Ω → ℝ} {V t : ℝ}
    (h : HasIndependentBlock μ A B Y V) (ht : 0 ≤ t) :
    μ {ω | t ≤ |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * t^2 / V)) := by
  obtain ⟨n, bg, laws, T, f, hbg, hlaws, hT, hf, hd, heq⟩ := h
  have hs : MeasurableSet {z | t ≤ |blockDeviation laws f z|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_blockDeviation laws hf))
  have hset : {ω | t ≤ |Y ω|} =ᵐ[μ] (T ⁻¹' {z | t ≤ |blockDeviation laws f z|}) := by
    filter_upwards [heq] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hω, Function.comp_apply]
  rw [measure_congr hset, ← Measure.map_apply hT.measurable hs, hT.map_eq]
  exact mcdiarmid_background bg laws hf hd ht

/-- Counts of order j^p and per-coordinate effects of order j^(-p) give a
sum of squares of at most order j^(-2), for any p ≥ 2. This includes the
direction-only version of the argument in §7 when the dimension is two. -/
theorem sum_sq_of_block_sizes {ι : Type*} [Fintype ι] {j p : ℕ} {b : ι → ℝ≥0} {C K : ℝ}
    (hj : 1 ≤ j) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hn : (Fintype.card ι : ℝ) ≤ C * (j : ℝ)^p) (hb : ∀ i, (b i : ℝ) ≤ K / (j : ℝ)^p) :
    (∑ i, (b i : ℝ)^2) ≤ (C * K^2) / (j : ℝ)^2 := by
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  calc
    _ ≤ ∑ _ : ι, (K / (j : ℝ)^p)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (b i).coe_nonneg (hb i) 2
    _ = (Fintype.card ι : ℝ) * (K / (j : ℝ)^p)^2 := by simp
    _ ≤ C * (j : ℝ)^p * (K / (j : ℝ)^p)^2 :=
      mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = (C * K^2) / (j : ℝ)^p := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ hj' hp)

/-- Independent blocks with a uniform quadratic bound on total variance cost
supply the mesh tail used in the almost sure convergence theorem. -/
theorem MeshTail.of_independent_blocks {mesh : ℕ → Finset α} {X : ℕ → α → Ω → ℝ}
    {D : ℝ} (hD : 0 < D)
    (hb : ∀ᶠ j in atTop, ∀ x ∈ mesh j, HasIndependentBlock μ A B (X j x) (D / (j : ℝ)^2)) :
    MeshTail μ mesh X := by
  intro t ht
  refine ⟨2 * t^2 / D, by positivity, ?_⟩
  filter_upwards [hb] with j hj
  intro x hx
  have he : -(2 * t^2 / D) * (j : ℝ)^2 = -2 * t^2 / (D / (j : ℝ)^2) := by
    rw [div_div_eq_mul_div]
    ring
  rw [he]
  exact (hj x hx).measure_abs_ge ht.le

end BerryTabor
