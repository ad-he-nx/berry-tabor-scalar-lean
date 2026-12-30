module

public import BerryTabor.MatchingUnitProfile
public import BerryTabor.MatchingObservable

@[expose] public section


/-!
# Measurable observations of the cube profile

A common Borel test for all Hamiltonians agrees with their profile
integrals on the full locus of positive directional derivative.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Topology Filter Matching
open scoped ENNReal

theorem Matching.measurable_densityValue_map {V Ω : Type*} [MeasurableSpace V]
    [MeasurableSpace Ω] (μ : Measure V) [SFinite μ] {H : Ω → V → ℝ}
    (hm : Measurable (fun z : Ω × V => H z.1 z.2)) :
    Measurable (fun z : Ω × ℝ => densityValue (μ.map (H z.1)) z.2) := by
  apply Measurable.liminf
  intro j
  apply Measurable.const_mul
  apply Measurable.ennreal_toReal
  let t : ℝ := 1 / (j+1 : ℝ)
  let T := {p : (Ω × ℝ) × V | H p.1.1 p.2 ∈ Ioc p.1.2 (p.1.2 + t)}
  have hh : Measurable (fun p : (Ω × ℝ) × V => H p.1.1 p.2) :=
    hm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_fst.snd hh).inter
      (measurableSet_le hh (measurable_fst.snd.add_const _))
  have hi : Measurable (T.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hT
  have hli := hi.lintegral_prod_right' (ν := μ)
  have ha (u : Ω) : Measurable (H u) := hm.comp measurable_prodMk_left
  have he (z : Ω × ℝ) :
      μ.map (H z.1) (Ioc z.2 (z.2 + t)) =
        ∫⁻ y, T.indicator (fun _ => (1 : ℝ≥0∞)) (z, y) ∂μ := by
    have hm' := ha z.1 (measurableSet_Ioc (a := z.2) (b := z.2 + t))
    rw [Measure.map_apply (ha z.1) measurableSet_Ioc]
    have hfun : (fun y => T.indicator (fun _ => (1 : ℝ≥0∞)) (z, y)) =
        (H z.1 ⁻¹' Ioc z.2 (z.2 + t)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      simp only [Set.indicator, T, mem_ofPred_eq, mem_preimage]
    rw [hfun, lintegral_indicator hm', setLIntegral_const, one_mul]
  change Measurable (fun z : Ω × ℝ => μ.map (H z.1) (Ioc z.2 (z.2 + t)))
  simp_rw [he]
  exact hli

namespace Rare.Box.UnitGrid

variable {d : ℕ}

def observable (H : Point d → ℝ) (p : Test) (a b : ℝ) : ℝ :=
  ∫ x, Real.exp (-(p.mass * densityValue ((volume.restrict (core 0 1)).map H) x))
    ∂uniformBand a b

theorem observable_measurable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → Point d → ℝ}
    (hm : Measurable (fun z : Ω × Point d => H z.1 z.2)) (p : Test) (a b : ℝ) :
    Measurable (fun ξ => observable (H ξ) p a b) := by
  have : IsFiniteMeasure (uniformBand a b) := by
    constructor
    rw [uniformBand,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  have hh := measurable_densityValue_map (volume.restrict (core 0 1)) hm
  have hi := (Real.continuous_exp.measurable.comp (hh.const_mul p.mass).neg).stronglyMeasurable
  exact (hi.integral_prod_right' (ν := uniformBand a b)).measurable

theorem observable_eq {H : Point d → ℝ}
    (hp : (volume.restrict (core 0 1)).map H =
      volume.withDensity fun x => ENNReal.ofReal ((profile H).r x)) (p : Test) (a b : ℝ) :
    observable H p a b = ∫ x, (profile H).laplace p x ∂uniformBand a b := by
  by_cases hab : a ≤ b
  · have he := densityValue_eq (profile H) hp hab
    apply integral_congr_ae
    have ha : uniformBand a b ≪ volume.restrict (Icc a b) := Measure.smul_absolutelyContinuous
    filter_upwards [ha.ae_le he] with x hx
    rw [hx]
    rfl
  · simp [observable,uniformBand,Icc_eq_empty_of_lt (lt_of_not_ge hab)]

end Rare.Box.UnitGrid
end BerryTabor
