module

public import BerryTabor.RareRetained

@[expose] public section


/-!
# Comparing full and retained rectangles

A family of action slices can include the frozen coefficients as transverse
parameters. The image of the uncut perturbed domain is split into the image
of the retained cells and that of the discarded part.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

/-- Slicing description of the reference and the full perturbed domain. -/
structure Rectangle (σ : Measure ℝ) (r : Profile) (m D δ η V d : ℝ) where
  Z : Type
  [mZ : MeasurableSpace Z]
  μ : Measure Z
  [finite : IsFiniteMeasure μ]
  a : Z → ℝ
  b : Z → ℝ
  left : Measurable a
  right : Measurable b
  B : Slices a b m
  F : Slices a b m
  map : Measurable (fun p : Z × ℝ => (B.branch p.1).f p.2)
  reference : Measurable (fun p : Z × ℝ => (F.branch p.1).f p.2)
  target : ((μ.prod volume).restrict {p : Z × ℝ | p.2 ∈ Icc (a p.1) (b p.1)}).map
    (fun p => (F.branch p.1).f p.2) = projected r.r
  removed : Measure ℝ
  [finite_removed : IsFiniteMeasure removed]
  domain : ((μ.prod volume).restrict {p : Z × ℝ | p.2 ∈ Icc (a p.1) (b p.1)}).map
    (fun p => (B.branch p.1).f p.2) = σ + removed
  volume_bound : removed.real univ ≤ d
  width : μ.real univ ≤ V
  change : ∀ᵐ z ∂μ, ∀ x ∈ Icc (a z) (b z), |(B.branch z).f x - (F.branch z).f x| ≤ δ
  derivative : ∀ᵐ z ∂μ, ∀ x ∈ Icc (a z) (b z), |(B.branch z).J x - (F.branch z).J x| ≤ η
  regular : ∀ᵐ z ∂μ, (B.branch z).Regular D

attribute [instance] Rectangle.mZ Rectangle.finite Rectangle.finite_removed

namespace Rectangle

variable {σ : Measure ℝ} {r : Profile} {m D δ η V d : ℝ}
    (P : Rectangle σ r m D δ η V d)

lemma reference_eq : P.F.density P.μ =ᵐ[volume] r.r := by
  have he := P.target
  rw [P.F.pushforward P.μ P.left P.right P.reference] at he
  have h1 := ae_le_of_projected_le (P.F.measurable_density _) r.nonneg he.le
  have h2 := ae_le_of_projected_le r.measurable (P.F.nonneg _) he.ge
  exact h1.antisymm h2

lemma domain_eq : projected (P.B.density P.μ) = σ + P.removed := by
  have he := P.domain
  rw [P.B.pushforward P.μ P.left P.right P.map] at he
  exact he

include P in
theorem error [IsFiniteMeasure σ] {l u : ℝ} (hlu : l < u)
    (hm : 0 < m) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {ρ : ℝ → ℝ} (hc : Continuous ρ) (hn : ∀ e, 0 ≤ ρ e) (hρ : projected ρ = σ) :
    (∫ e, |ρ e - r.r e| ∂(Band.physical hlu).μ) ≤
      (u-l)⁻¹ * d + Slices.cost m D δ η (2 * (u-l)⁻¹) V := by
  have ht : (∫ e, |ρ e - r.r e| ∂(Band.physical hlu).μ) =
      ∫ e, |ρ e - P.F.density P.μ e| ∂(Band.physical hlu).μ := by
    change (∫ e, |ρ e - r.r e| ∂uniformBand l u) =
      ∫ e, |ρ e - P.F.density P.μ e| ∂uniformBand l u
    rw [uniformBand, integral_smul_measure, integral_smul_measure]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae P.reference_eq] with e he
    rw [he]
  rw [ht]
  refine P.B.projection_gap P.F P.μ hlu hδ hη hD hm P.width P.change P.derivative P.regular
    hc hn ?_ ?_
  · rw [P.domain_eq,hρ]
    exact le_add_of_nonneg_right bot_le
  · rw [P.domain_eq,hρ, measureReal_add_apply]
    exact add_le_add_right ((measureReal_mono (subset_univ _)).trans P.volume_bound) _

end Rectangle
end BerryTabor.Rare
