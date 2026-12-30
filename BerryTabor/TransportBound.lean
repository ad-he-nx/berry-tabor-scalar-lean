module

public import BerryTabor.TransverseSeries

@[expose] public section


/-! # Entry bounds obtained from local geometry -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Integral
open MeasureTheory Set Filter Topology Stationary Toroidal
open Rare.Box (Label)
variable {d n : ℕ} {θ : Offset d}

theorem Localized.bound (A : Localized θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w, ‖A.read h z w‖ ≤ B := by
  obtain ⟨n,f,hf⟩ := A.covered.split A.smooth A.regular A.compact
  obtain ⟨C,hC,hc⟩ := hf 0
  obtain ⟨B,hB,hb,he⟩ := (result f).series.error 0
  refine ⟨C + ∑' w, B w,add_nonneg hC (tsum_nonneg hb),?_⟩
  filter_upwards [hc,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t ht (hp : 0 < t) (hl : t < 1) z w
  have hv := ht z w
  simp_rw [Term.eval _ t hp] at hv
  rw [← AngularOutput.combine_eval,pow_zero,mul_one] at hv
  change ‖A.read t z w - (result f).evaluate t _ _‖ ≤ C at hv
  rw [AngularOutput.value _ θ hp] at hv
  have hu := he t hp hl.le (Stationary.midpoint θ t z w) w
  rw [Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] at hu
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add hv (hu.trans (hB.le_tsum w (fun x _ => hb x))))

end BerryTabor.Canonical.Transport.Integral
