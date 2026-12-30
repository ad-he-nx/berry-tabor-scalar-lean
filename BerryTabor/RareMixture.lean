module

public import BerryTabor.RareRatio

@[expose] public section


/-!
# Marginalizing the other affine coefficients

Averaging conditional densities preserves the density bound and the energy
and action variation estimates. The identities of laws are proved using
Tonelli's theorem.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

/-- Two-stage realization of a single-site law. -/
structure Mixture {V W U : Type*} [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace U]
    (ν : Measure V) (μ : Measure W) (P : Measure U) (x : U → ℝ) (C K : ℝ) where
  expose : V × W → U
  preserves : MeasurePreserving expose (ν.prod μ) P
  ρ : V → ℝ → ℝ
  measurable : Measurable (Function.uncurry ρ)
  bounded : ∀ᵐ v ∂ν, ∀ e, ρ v e ≤ C
  marginal : ∀ᵐ v ∂ν, Marginal μ (fun u => x (expose (v,u))) (ρ v) K

namespace Mixture

variable {V W U : Type*} [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace U]
    {ν : Measure V} {μ : Measure W} {P : Measure U} {x : U → ℝ} {C K : ℝ}
    (X : Mixture ν μ P x C K)

def mean (e : ℝ) : ℝ := ∫ v, X.ρ v e ∂ν

include X in
lemma nonneg_ae (e : ℝ) : 0 ≤ᵐ[ν] fun v => X.ρ v e := by
  filter_upwards [X.marginal] with v hv
  exact hv.nonneg e

lemma nonneg (e : ℝ) : 0 ≤ X.mean e :=
  integral_nonneg_of_ae (X.nonneg_ae e)

variable [IsProbabilityMeasure ν]

lemma integrable (e : ℝ) : Integrable (fun v => X.ρ v e) ν := by
  refine (integrable_const C).mono' X.measurable.of_uncurry_right.aestronglyMeasurable ?_
  filter_upwards [X.bounded, X.marginal] with v hb hm
  rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg e)]
  exact hb e

lemma bound (e : ℝ) : X.mean e ≤ C := by
  have ht := integral_mono_ae (X.integrable e) (integrable_const C)
    (show (fun v => X.ρ v e) ≤ᵐ[ν] (fun _ => C) by
      filter_upwards [X.bounded] with v hv
      exact hv e)
  simpa [mean] using ht

lemma mean_diff {y : U → ℝ} (Y : Mixture ν μ P y C K) (e t : ℝ) {D : ℝ}
    (h : ∀ᵐ v ∂ν, |X.ρ v e - Y.ρ v t| ≤ D) : |X.mean e - Y.mean t| ≤ D := by
  unfold mean
  rw [← integral_sub (X.integrable e) (Y.integrable t), ← Real.norm_eq_abs]
  have hb : ∀ᵐ v ∂ν, ‖X.ρ v e - Y.ρ v t‖ ≤ D := by simpa [Real.norm_eq_abs] using h
  simpa using norm_integral_le_of_norm_le_const hb

lemma lip (e t : ℝ) : |X.mean e - X.mean t| ≤ K * |e - t| := by
  refine X.mean_diff X e t ?_
  filter_upwards [X.marginal] with v hv
  exact hv.lipschitz e t

theorem law [SFinite μ] (hx : Measurable x) :
    P.map x = volume.withDensity (fun e => ENNReal.ofReal (X.mean e)) := by
  ext s hs
  rw [Measure.map_apply hx hs, ← X.preserves.measure_preimage (hx hs).nullMeasurableSet,
    Measure.prod_apply (X.preserves.measurable (hx hs)), withDensity_apply _ hs]
  calc
    _ = ∫⁻ v, ∫⁻ e in s, ENNReal.ofReal (X.ρ v e) ∂volume ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [X.marginal] with v hv
      have hm : Measurable (fun u => x (X.expose (v,u))) :=
        hx.comp (X.preserves.measurable.comp measurable_prodMk_left)
      rw [← withDensity_apply _ hs, ← hv.law, Measure.map_apply hm hs]
      rfl
    _ = ∫⁻ e in s, ∫⁻ v, ENNReal.ofReal (X.ρ v e) ∂ν ∂volume :=
      lintegral_lintegral_swap (f := fun v e => ENNReal.ofReal (X.ρ v e))
        X.measurable.ennreal_ofReal.aemeasurable
    _ = _ := lintegral_congr fun e =>
      (ofReal_integral_eq_lintegral_ofReal (X.integrable e) (X.nonneg_ae e)).symm

theorem toMarginal [SFinite μ] (hx : Measurable x) (hK : 0 ≤ K) :
    Marginal P x X.mean K := by
  refine ⟨?_,X.nonneg,X.law hx,X.lip⟩
  refine (LipschitzWith.of_dist_le_mul (K := ⟨K,hK⟩) ?_).continuous
  intro e t
  rw [Real.dist_eq, Real.dist_eq]
  exact X.lip e t

end Mixture
end BerryTabor.Rare
