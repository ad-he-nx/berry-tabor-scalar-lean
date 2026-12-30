module

public import BerryTabor.RareMixture
public import BerryTabor.RareCoefficient

@[expose] public section


/-!
# Single-site estimates from a bounded coefficient law

The scalar coefficient is exposed after fixing the other coordinates. Its
level map need only agree with the differentiable branch on [-1,1].
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

namespace Weight

variable {a b C W : ℝ} (P : Weight a b C W)

lemma supported : ∀ᵐ x ∂P.law, x ∈ Icc a b :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

lemma interval : IntervalBound P.law (2 * C) := by
  intro c r hr
  let s := Icc (c-r) (c+r)
  have he : P.law s ≤ ENNReal.ofReal (2*C*r) := by
    unfold law
    rw [withDensity_apply _ measurableSet_Icc]
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal C ∂(volume.restrict (Icc a b)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)] with x hx
        exact ENNReal.ofReal_le_ofReal (P.bounded x hx)
      _ ≤ ENNReal.ofReal C * volume s := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
      _ = _ := by
        unfold s
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul P.C_nonneg]
        congr 1
        ring
  have hc := P.C_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

lemma coefficient (Q : Weight (-1) 1 C W) : CoefficientLaw Q.law (2*C) :=
  ⟨Q.interval,Q.supported⟩

end Weight

/-- An exposed site with varying background coefficients. -/
structure Site {V U : Type*} [MeasurableSpace V] [MeasurableSpace U] {C W : ℝ}
    (ν : Measure V) (w : Weight (-1) 1 C W) (P : Measure U) (x : U → ℝ) (m D : ℝ) where
  expose : V × ℝ → U
  preserves : MeasurePreserving expose (ν.prod w.law) P
  branch : V → Branch (-1) 1 m
  branch_measurable : ∀ᵐ v ∂ν, Measurable (branch v).f
  level : ∀ᵐ v ∂ν, ∀ u ∈ Icc (-1 : ℝ) 1, x (expose (v,u)) = (branch v).f u
  regular : ∀ᵐ v ∂ν, (branch v).Regular D
  measurable : Measurable (fun z : V × ℝ => (branch z.1).density w.w z.2)
  D_nonneg : 0 ≤ D

namespace Site

variable {V U : Type*} [MeasurableSpace V] [MeasurableSpace U] {m C W D : ℝ}
    {ν : Measure V} {w : Weight (-1) 1 C W} {P : Measure U} {x : U → ℝ}
    (X : Site ν w P x m D)

def mix : Mixture ν w.law P x (C / m) ((W + C * D) / m^2) where
  expose := X.expose
  preserves := X.preserves
  ρ v := (X.branch v).density w.w
  measurable := X.measurable
  bounded := ae_of_all _ fun v => (X.branch v).density_bound w.C_nonneg w.bounded
  marginal := by
    filter_upwards [X.level,X.regular,X.branch_measurable] with v hv hr hf
    have H := (X.branch v).marginal w X.D_nonneg hr hf
    refine ⟨H.continuous,H.nonneg,?_,H.lipschitz⟩
    refine (Measure.map_congr ?_).trans H.law
    filter_upwards [w.supported] with u hu
    exact hv u hu

variable [IsProbabilityMeasure ν]

theorem marginal [SFinite w.law] (hx : Measurable x) :
    Marginal P x X.mix.mean ((W + C * D) / m^2) := by
  have hC := w.C_nonneg
  have hW := w.W_nonneg
  have hD := X.D_nonneg
  exact X.mix.toMarginal hx (by positivity)

theorem bound (e : ℝ) : X.mix.mean e ≤ C / m := X.mix.bound e

/-- Variation across an action cell, using common frozen coordinates. -/
theorem oscillation {y : U → ℝ} (Y : Site ν w P y m D)
    {R h : ℝ} (hRh : 0 ≤ R*h)
    (hf : ∀ᵐ v ∂ν, ∀ u ∈ Icc (-1 : ℝ) 1, |(X.branch v).f u - (Y.branch v).f u| ≤ R*h)
    (hj : ∀ᵐ v ∂ν, ∀ u ∈ Icc (-1 : ℝ) 1, |(X.branch v).J u - (Y.branch v).J u| ≤ R*h)
    (e : ℝ) :
    |X.mix.mean e - Y.mix.mean e| ≤ (W + C * D + C) * R * h / m^2 := by
  refine X.mix.mean_diff Y.mix e e ?_
  filter_upwards [hf,hj,X.regular] with v hv hw hr
  exact (X.branch v).density_space (Y.branch v) w hRh X.D_nonneg hv hw hr e

end Site
end BerryTabor.Rare
