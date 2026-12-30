module

public import BerryTabor.RareProjection

@[expose] public section


/-!
# Families of transverse action slices

The parameter may also carry all the random coefficients. Its measure is
finite and need not be normalized. The endpoints of the longitudinal
interval may vary with the transverse parameter.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

structure Slices {Z : Type*} [MeasurableSpace Z] (a b : Z → ℝ) (m : ℝ) where
  branch : ∀ z, Branch (a z) (b z) m
  measurable : Measurable (fun p : Z × ℝ => (branch p.1).slice p.2)

namespace Slices

variable {Z : Type*} [MeasurableSpace Z] {a b : Z → ℝ} {m D δ η W : ℝ}
    (B F : Slices a b m) (μ : Measure Z)

def density (e : ℝ) := ∫ z, (B.branch z).slice e ∂μ

lemma nonneg (e : ℝ) : 0 ≤ B.density μ e :=
  integral_nonneg fun z => (B.branch z).slice_nonneg e

variable [IsFiniteMeasure μ]

lemma measurable_density : Measurable (B.density μ) := by
  have hm := B.measurable.stronglyMeasurable.integral_prod_left' (μ := μ)
  exact hm.measurable

lemma integrable (e : ℝ) : Integrable (fun z => (B.branch z).slice e) μ := by
  refine (integrable_const (1/m)).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (B.measurable.comp measurable_prodMk_right).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg ((B.branch z).slice_nonneg e)]
    exact (B.branch z).slice_bound e

/-- In a cube of width r the transverse measure is at most r^(d-1). -/
lemma density_bound (e : ℝ) : B.density μ e ≤ μ.real univ * (1/m) := by
  have hb := integral_mono (B.integrable μ e) (integrable_const (1/m))
    (fun z => (B.branch z).slice_bound e)
  simpa only [integral_const,smul_eq_mul,density] using hb

lemma integrable_prod (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun p : Z × ℝ => (B.branch p.1).slice p.2) (μ.prod ν) := by
  refine (integrable_const (1/m)).mono' B.measurable.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((B.branch p.1).slice_nonneg p.2)]
  exact (B.branch p.1).slice_bound p.2

lemma integrable_density (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (B.density μ) ν := (B.integrable_prod μ ν).integral_prod_right

/-- Full change of variables, allowing a different interval on each slice. -/
theorem pushforward (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable (fun p : Z × ℝ => (B.branch p.1).f p.2)) :
    ((μ.prod volume).restrict {p : Z × ℝ | p.2 ∈ Icc (a p.1) (b p.1)}).map
      (fun p => (B.branch p.1).f p.2) =
      volume.withDensity (fun e => ENNReal.ofReal (B.density μ e)) := by
  ext s hs
  have hd : MeasurableSet {p : Z × ℝ | p.2 ∈ Icc (a p.1) (b p.1)} :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs),
    Measure.prod_apply ((hf hs).inter hd), withDensity_apply _ hs]
  calc
    _ = ∫⁻ z, ∫⁻ e in s, ENNReal.ofReal ((B.branch z).slice e) ∂volume ∂μ := by
      refine lintegral_congr fun z => ?_
      have hm : Measurable (B.branch z).f := hf.comp (measurable_prodMk_left (x := z))
      rw [← withDensity_apply _ hs]
      change volume ((B.branch z).f ⁻¹' s ∩ Icc (a z) (b z)) =
        volume.withDensity (fun e => ENNReal.ofReal ((B.branch z).density (fun _ => 1) e)) s
      rw [← (B.branch z).uniform_pushforward hm, Measure.map_apply hm hs,
        Measure.restrict_apply (hm hs)]
    _ = ∫⁻ e in s, ∫⁻ z, ENNReal.ofReal ((B.branch z).slice e) ∂μ ∂volume :=
      lintegral_lintegral_swap (f := fun z e => ENNReal.ofReal ((B.branch z).slice e))
        B.measurable.ennreal_ofReal.aemeasurable
    _ = _ := lintegral_congr fun e =>
      (ofReal_integral_eq_lintegral_ofReal (B.integrable μ e)
        (ae_of_all _ fun z => (B.branch z).slice_nonneg e)).symm

/-- Mean L¹ error of the perturbed family on the full domain. -/
theorem projection_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : IntervalBound ν W) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hf : ∀ᵐ z ∂μ, ∀ x ∈ Icc (a z) (b z), |(B.branch z).f x - (F.branch z).f x| ≤ δ)
    (hj : ∀ᵐ z ∂μ, ∀ x ∈ Icc (a z) (b z), |(B.branch z).J x - (F.branch z).J x| ≤ η)
    (hr : ∀ᵐ z ∂μ, (B.branch z).Regular D) :
    (∫ e, |B.density μ e - F.density μ e| ∂ν) ≤
      μ.real univ * ((D * δ + η) / m^2 + 2 * W * δ / m) := by
  let f (z : Z) (e : ℝ) := |(B.branch z).slice e - (F.branch z).slice e|
  have hi : Integrable (Function.uncurry f) (μ.prod ν) :=
    ((B.integrable_prod μ ν).sub (F.integrable_prod μ ν)).abs
  calc
    _ ≤ ∫ e, ∫ z, f z e ∂μ ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        hi.integral_prod_right (ae_of_all _ fun e => ?_)
      dsimp only [density]
      rw [← integral_sub (B.integrable μ e) (F.integrable μ e)]
      exact abs_integral_le_integral_abs
    _ = ∫ z, ∫ e, f z e ∂ν ∂μ := (integral_integral_swap (f := f) hi).symm
    _ ≤ ∫ _ : Z, ((D * δ + η) / m^2 + 2 * W * δ / m) ∂μ := by
      refine integral_mono_ae hi.integral_prod_left (integrable_const _) ?_
      filter_upwards [hf,hj,hr] with z h1 h2 h3
      exact (B.branch z).projection_integral (F.branch z) hint hδ hη hD h1 h2 h3
    _ = _ := by rw [integral_const, smul_eq_mul]

end Slices
end BerryTabor.Rare
