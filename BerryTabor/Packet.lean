module

public import BerryTabor.UpperWeyl
public import BerryTabor.RarePhase

@[expose] public section


/-! # A one-sided band bound from phase-space localization of eigenfunctions -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b : ℝ} {S : ℝ → SpectralBand} {d : ℕ}


namespace Packet

def variance (H : X → ℝ) (e : ℝ) (w : X → ℝ) (x : X) := (H x - e)^2 * w x

lemma localize (hm : Measurable H) {e r : ℝ} (he : e ∈ Icc a b) (hr : 0 < r)
    {w : X → ℝ} (hw : Integrable w μ) (hn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hv : Integrable (variance H e w) μ) :
    r^2 * (∫ x, w x ∂μ) ≤
      r^2 * (∫ x in H ⁻¹' Icc (a-r) (b+r), w x ∂μ) + ∫ x, variance H e w x ∂μ := by
  let D := H ⁻¹' Icc (a-r) (b+r)
  have hd : MeasurableSet D := hm measurableSet_Icc
  rw [← integral_indicator hd,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hw.indicator hd).const_mul _) hv]
  apply integral_mono_ae (hw.const_mul _)
    (((hw.indicator hd).const_mul _).add hv)
  filter_upwards [hn] with x hx
  by_cases h : x ∈ D
  · rw [Pi.add_apply,indicator_of_mem h]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hx)
  rw [Pi.add_apply,indicator_of_notMem h,mul_zero,zero_add]
  change H x ∉ Icc (a-r) (b+r) at h
  have hs : r ≤ |H x-e| := by
    rw [le_abs]
    simp only [mem_Icc,not_and_or,not_le] at h
    rcases h with h|h
    · exact .inr (by linarith [he.1])

    · exact .inl (by linarith [he.2])
  apply mul_le_mul_of_nonneg_right _ hx
  exact (pow_le_pow_left₀ hr.le hs 2).trans_eq (sq_abs _)

/-- Weights may be squared overlaps with a normalized wave packet, or a sum over
a partition of unity. Only the band eigenfunctions enter the conditions. -/
structure Frame (μ : Measure X) (H : X → ℝ) (P : Spectrum) (t ε : ℝ) where
  w : P.Label → X → ℝ
  integrable : ∀ i, Integrable (w i) μ
  nonneg : ∀ i, ∀ᵐ x ∂μ, 0 ≤ w i x
  mass : ∀ i, (∫ x, w i x ∂μ) = t
  bessel : ∀ᵐ x ∂μ, ∑ i, w i x ≤ 1
  finite : ∀ i, Integrable (variance H (P.level i) (w i)) μ
  residual : ∀ i, (∫ x, variance H (P.level i) (w i) x ∂μ) ≤ ε * t

end Packet
end BerryTabor
