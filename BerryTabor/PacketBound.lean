module

public import BerryTabor.Packet

@[expose] public section


/-! # The finite-dimensional counting inequality for a frame -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b : ℝ} {S : ℝ → SpectralBand} {d : ℕ}

namespace Packet

theorem Frame.count {r t ε : ℝ} {P : Spectrum} (F : Frame μ H P t ε)
    (hm : Measurable H) (hP : ∀ i, P.level i ∈ Icc a b) (hr : 0 < r)
    (hfin : μ (H ⁻¹' Icc (a-r) (b+r)) ≠ ⊤) :
    (r^2-ε)*(t*P.size) ≤ r^2 * μ.real (H ⁻¹' Icc (a-r) (b+r)) := by
  let D := H ⁻¹' Icc (a-r) (b+r)
  have hh (i : P.Label) : (r^2-ε)*t ≤ r^2 * (∫ x in D, F.w i x ∂μ) := by
    have hu := localize hm (hP i) hr (F.integrable i) (F.nonneg i) (F.finite i)
    rw [F.mass] at hu
    unfold D
    linarith only [hu,F.residual i]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => (F.integrable i).integrableOn)] at hs
  have : IsFiniteMeasure (μ.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩

  have hb : (∫ x in D, ∑ i, F.w i x ∂μ) ≤ μ.real D := by
    refine le_trans (integral_mono_ae
      (integrable_finsetSum _ (fun i _ => (F.integrable i).integrableOn))
      (integrable_const (1:ℝ)) (ae_restrict_of_ae F.bessel)) ?_
    simp
  unfold Spectrum.size
  exact (by ring : (r^2-ε)*(t*(Fintype.card P.Label : ℝ)) =
    (Fintype.card P.Label : ℝ) * ((r^2-ε)*t)).trans_le
    (hs.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))

end Packet
end BerryTabor
