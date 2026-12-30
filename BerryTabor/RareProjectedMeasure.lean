module

public import BerryTabor.RareSlices
public import BerryTabor.RareCellSite
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section


/-!
# Projection as a measure

Averaging a continuous family of coefficient densities over the action
variable gives the density of the image of the product measure. Comparing
image measures permits a.e. versions of the slicing formula, even when
the cell estimates require bounds at every energy.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

def projected (ρ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun e => ENNReal.ofReal (ρ e)

lemma ae_le_of_projected_le {ρ τ : ℝ → ℝ}
    (hρ : Measurable ρ) (ht : ∀ e, 0 ≤ τ e) (h : projected ρ ≤ projected τ) :
    ρ ≤ᵐ[volume] τ := by
  have hh : (fun e => ENNReal.ofReal (ρ e)) ≤ᵐ[volume] (fun e => ENNReal.ofReal (τ e)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρ.ennreal_ofReal ?_
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs]
    exact h s
  filter_upwards [hh] with e he
  exact (ENNReal.ofReal_le_ofReal_iff (ht e)).mp he

lemma continuous_le_of_projected_le {ρ τ : ℝ → ℝ} {S : ℝ}
    (hρ : Continuous ρ) (ht : ∀ e, 0 ≤ τ e) (h : projected ρ ≤ projected τ)
    (hb : ∀ e, τ e ≤ S) (e : ℝ) : ρ e ≤ S := by
  have he : (fun e => min (ρ e) S) =ᵐ[volume] ρ := by
    filter_upwards [ae_le_of_projected_le hρ.measurable ht h] with t hu
    exact min_eq_left (hu.trans (hb t))
  have hg := congrFun (Measure.eq_of_ae_eq he (hρ.min continuous_const) hρ) e
  exact min_eq_left_iff.mp hg

/-- A family with a density at each action site. -/
structure Field {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    (P : Measure U) (x : Z → U → ℝ) (C K : ℝ) where
  ρ : Z → ℝ → ℝ
  measurable : Measurable (Function.uncurry x)
  mg : ∀ e, Measurable (fun z => ρ z e)
  bounded : ∀ z e, ρ z e ≤ C
  marginal : ∀ z, Marginal P (x z) (ρ z) K

namespace Field

variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {P : Measure U} {x : Z → U → ℝ} {C K : ℝ} (X : Field P x C K) (μ : Measure Z)

def density (e : ℝ) : ℝ := ∫ z, X.ρ z e ∂μ

lemma joint : Measurable (Function.uncurry X.ρ) := by
  have hh := measurable_uncurry_of_continuous_of_measurable
    (u := fun e z => X.ρ z e) (fun z => (X.marginal z).continuous) X.mg
  exact hh.comp measurable_swap

lemma nonneg (e : ℝ) : 0 ≤ X.density μ e :=
  integral_nonneg (fun z => (X.marginal z).nonneg e)

variable [IsFiniteMeasure μ]

lemma integrable (e : ℝ) : Integrable (fun z => X.ρ z e) μ := by
  refine (integrable_const C).mono' (X.mg e).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((X.marginal z).nonneg e)]
  exact X.bounded z e

lemma continuous (hK : 0 ≤ K) : Continuous (X.density μ) := by
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  refine (LipschitzWith.of_dist_le_mul (K := ⟨K * μ.real univ, mul_nonneg hK hm⟩) ?_).continuous
  intro e t
  unfold density
  rw [Real.dist_eq, Real.dist_eq, ← integral_sub (X.integrable μ e) (X.integrable μ t),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := K * |e-t|) (ae_of_all _ fun z => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact (X.marginal z).lipschitz e t
  · exact mul_right_comm K _ _

theorem pushforward [SFinite P] :
    (μ.prod P).map (Function.uncurry x) = projected (X.density μ) := by
  ext s hs
  rw [Measure.map_apply X.measurable hs, Measure.prod_apply (X.measurable hs),
    projected, withDensity_apply _ hs]
  calc
    _ = ∫⁻ z, ∫⁻ e in s, ENNReal.ofReal (X.ρ z e) ∂volume ∂μ := by
      refine lintegral_congr fun z => ?_
      rw [← withDensity_apply _ hs, ← (X.marginal z).law,
        Measure.map_apply X.measurable.of_uncurry_left hs]
      rfl
    _ = ∫⁻ e in s, ∫⁻ z, ENNReal.ofReal (X.ρ z e) ∂μ ∂volume :=
      lintegral_lintegral_swap (f := fun z e => ENNReal.ofReal (X.ρ z e))
        X.joint.ennreal_ofReal.aemeasurable
    _ = _ := lintegral_congr fun e =>
      (ofReal_integral_eq_lintegral_ofReal (X.integrable μ e)
        (ae_of_all _ fun z => (X.marginal z).nonneg e)).symm

/-- An almost-everywhere bound obtained by slicing in the action variable
therefore bounds the continuous density at every energy. -/
theorem of_slice [SFinite P] {Y : Type*} [MeasurableSpace Y] {a b : Y → ℝ}
    {m S : ℝ} (F : Slices a b m) (ν : Measure Y) [IsFiniteMeasure ν] (hK : 0 ≤ K)
    (he : (μ.prod P).map (Function.uncurry x) ≤ projected (F.density ν))
    (hs : ν.real univ * (1/m) ≤ S) (e : ℝ) :
    X.density μ e ≤ S := by
  rw [X.pushforward μ] at he
  exact continuous_le_of_projected_le (X.continuous μ hK) (F.nonneg ν) he
    (fun t => (F.density_bound ν t).trans hs) e

end Field
end BerryTabor.Rare
