module

public import BerryTabor.RareCoefficient

@[expose] public section


/-!
# Affine perturbations with a smooth lower-order remainder

This module keeps the remainder explicitly. Once the other coordinates have
been frozen, the two levels are affine in u and v up to h times a function
with bounded differences. An analogous mixed difference bound is used for
the difference of the remainders. Averaging over all frozen coordinates
then yields the joint small-window estimate for the actual pair law.
-/

open Filter MeasureTheory Set

noncomputable section

namespace BerryTabor.Rare

/-- Two sites with a chosen transverse coefficient. Constants independent
of these two coefficients may depend on all frozen coordinates. -/
structure AffinePair (f g : ℝ × ℝ → ℝ) (h A δ κ D : ℝ) where
  c : ℝ
  d : ℝ
  f₀ : ℝ
  g₀ : ℝ
  R : ℝ × ℝ → ℝ
  S : ℝ × ℝ → ℝ
  c_bound : |c| ≤ 1
  d_bound : κ * δ ≤ |d|
  level_f : ∀ w, inBox w → f w = f₀ + A * (w.2 + c * w.1) + h * R w
  level_g : ∀ w, inBox w → g w = g₀ + A * (w.2 + (c+d) * w.1) + h * S w
  regular : ∀ x, inBox x → ∀ y, inBox y →
    |R x - R y| ≤ D * (|x.2-y.2| + |x.1-y.1|)
  mixed : ∀ x, inBox x → ∀ y, inBox y →
    |(S x - R x) - (S y - R y)| ≤ D * δ * (|x.2-y.2| + |x.1-y.1|)

def AffinePair.linear {f g : ℝ × ℝ → ℝ} {h A δ κ D : ℝ} (P : AffinePair f g h A δ κ D)
    (hh : 0 ≤ h) (hA : 0 < A) (hδ : 0 < δ) (hk : κ ≤ 1) (hsmall : h * D ≤ κ / 16 * A) :
    LinearPair f g A δ κ where
  c := P.c
  d := P.d
  c_bound := P.c_bound
  d_bound := P.d_bound
  first := by
    intro x hx y hy
    rw [P.level_f x hx, P.level_f y hy, show
      P.f₀ + A * (x.2 + P.c*x.1) + h*P.R x - (P.f₀ + A * (y.2 + P.c*y.1) + h*P.R y) -
        A * (x.2-y.2 + P.c*(x.1-y.1)) = h*(P.R x - P.R y) by ring,
      abs_mul, abs_of_nonneg hh]
    refine (mul_le_mul_of_nonneg_left (P.regular x hx y hy) hh).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith only [hsmall, mul_le_mul_of_nonneg_right hk hA.le, hA]
  difference := by
    intro x hx y hy
    rw [P.level_g x hx, P.level_f x hx, P.level_g y hy, P.level_f y hy]
    have he : P.g₀ + A*(x.2 + (P.c+P.d)*x.1) + h*P.S x -
        (P.f₀ + A*(x.2 + P.c*x.1) + h*P.R x) -
        (P.g₀ + A*(y.2 + (P.c+P.d)*y.1) + h*P.S y -
          (P.f₀ + A*(y.2 + P.c*y.1) + h*P.R y)) - A*P.d*(x.1-y.1) =
        h*((P.S x - P.R x) - (P.S y - P.R y)) := by ring
    rw [he, abs_mul, abs_of_nonneg hh]
    refine (mul_le_mul_of_nonneg_left (P.mixed x hx y hy) hh).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hδ.le) (by positivity)

/-- The coefficient law of one cube, arranged as the frozen coordinates and
the pair (v,u). A different rearrangement can be used for each pair of sites. -/
structure PairExposure {U : Type*} [MeasurableSpace U] (P : Measure U)
    (f g : U → ℝ) (h A δ κ D L : ℝ) where
  Background : Type
  [mB : MeasurableSpace Background]
  B : Measure Background
  [bp : IsProbabilityMeasure B]
  μ : Measure ℝ
  ν : Measure ℝ
  [mp : IsProbabilityMeasure μ]
  [np : IsProbabilityMeasure ν]
  law_v : CoefficientLaw μ L
  law_u : CoefficientLaw ν L
  expose : Background × ℝ × ℝ → U
  preserves : MeasurePreserving expose (B.prod (μ.prod ν)) P
  amplitude : ℝ
  lower : A ≤ amplitude
  affine : ∀ᵐ b ∂B, Nonempty (AffinePair
    (fun z => f (expose (b,z))) (fun z => g (expose (b,z))) h amplitude δ κ D)

attribute [instance] PairExposure.mB PairExposure.bp PairExposure.mp PairExposure.np

theorem PairExposure.joint {U : Type*} [MeasurableSpace U] {P : Measure U}
    {f g : U → ℝ} {h A δ κ D L : ℝ} (X : PairExposure P f g h A δ κ D L)
    (hf : Measurable f) (hg : Measurable g)
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hA : 0 < A) (hδ : 0 < δ) (hu : δ ≤ 1)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hsmall : h * D ≤ κ / 16 * A) :
    JointBound P f g A δ (32 * L ^ 2 / κ) := by
  intro e t ht
  let s := X.expose ⁻¹' jointWindow f g e t
  have hs := jointWindow_measurable hf hg e t
  have hs' : MeasurableSet s := X.preserves.measurable hs
  have hI : Integrable (s.indicator (1 : X.Background × ℝ × ℝ → ℝ)) (X.B.prod (X.μ.prod X.ν)) :=
    (integrable_const (1 : ℝ)).indicator hs'
  rw [← X.preserves.measureReal_preimage hs.nullMeasurableSet, ← integral_indicator_one hs',
    integral_prod _ hI]
  let c := 32 * L ^ 2 / κ * t^2 / (A^2 * δ)
  refine le_trans (b := ∫ _ : X.Background, c ∂X.B) ?_ (by simp [c])
  refine integral_mono_of_nonneg (ae_of_all _ fun b =>
    integral_nonneg fun z => indicator_nonneg (fun _ _ => zero_le_one) (b,z))
    (integrable_const c) ?_
  filter_upwards [X.affine] with b hb
  obtain ⟨H⟩ := hb
  have hx : Measurable (fun z => f (X.expose (b, z))) := hf.comp (X.preserves.measurable.comp (measurable_prodMk_left (x := b)))
  have hy : Measurable (fun z => g (X.expose (b, z))) := hg.comp (X.preserves.measurable.comp (measurable_prodMk_left (x := b)))
  have hA' := hA.trans_le X.lower
  have hsA := hsmall.trans (mul_le_mul_of_nonneg_left X.lower (by positivity : 0 ≤ κ / 16))
  have hbound := (H.linear hh hA' hδ hk' hsA).jointBound hL X.law_v X.law_u
    hA' hδ hu hk hk' hx hy e t ht
  rw [← integral_indicator_one (jointWindow_measurable hx hy e t)] at hbound
  exact hbound.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le X.lower 2) hδ.le))

end BerryTabor.Rare
