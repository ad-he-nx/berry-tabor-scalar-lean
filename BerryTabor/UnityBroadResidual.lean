module

public import BerryTabor.UnityBroadOscillation

@[expose] public section


/-! # The right matrix has the same principal symbol -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

local instance instBroadResidualCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instBroadResidualProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open scoped ComplexConjugate

namespace BroadEstimates
variable (ha : BroadEstimates a f r)

include ha


theorem residual :
    ∃ B : Label d → ℝ, (∀ k, 0 ≤ B k) ∧ Summable B ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k ξ,
      ‖ha.classical.principal.mode k ξ - FourierTable a h k ξ‖ ≤ h * B k * symbolWeight r ξ := by
  obtain ⟨C,hC,hc⟩ := ha.difference (decayOrder d)
  refine ⟨majorant (decayOrder d) C,majorant_nonneg _ hC,?_,?_⟩
  · simpa only [add_zero,pow_zero,mul_one] using majorant_summable (d := d) C 0
  filter_upwards [hc,ha.smooth.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    self_mem_nhdsWithin] with h hh hs (hp : 0 < h) k ξ
  have he : ha.classical.principal.mode k ξ = mFourierCoeff (a 0 ξ) k := by
    change mFourierCoeff (asAngular f ξ) k = _
    rw [show asAngular f ξ = a 0 ξ from funext fun t => (ha.initial t ξ).symm]
  rw [he,FourierTable,norm_sub_rev,subtract (hs ξ) (ha.frozen.smooth 0 ξ)]
  obtain ⟨hs',hb,hd⟩ := hh ξ
  have hw := mul_pos hp (symbolWeight_pos r ξ)
  rw [mul_comm h C,mul_assoc] at hb hd
  exact (majorant_estimate hC hw hs' hb hd k).trans_eq (by ring)

theorem rightResidual :
    ∃ B : Label d → ℝ, (∀ k, 0 ≤ B k) ∧ Summable B ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k n, let ξ := latticePoint h n
      ‖ha.classical.principal.mode k ξ - transposeMode (FourierTable a) h k ξ‖ ≤
        h * B k * symbolWeight r ξ := by
  obtain ⟨B,hB,hs,hb⟩ := ha.residual
  obtain ⟨N,hN⟩ := ha.oscillation
  obtain ⟨D,hD,ht,hd⟩ := hN N
  refine ⟨fun k => B (-k) + D (-k) * freq k ^ N,fun k =>
    add_nonneg (hB _) (mul_nonneg (hD _) (pow_nonneg (zero_le_one.trans (freq_ge k)) _)),?_,?_⟩
  · simpa only [Function.comp_def,Equiv.neg_apply,freq_neg] using
      (Equiv.neg (Label d)).summable_iff.mpr (hs.add ht)
  filter_upwards [hb,hd] with h hb' hd' k n
  let ξ := latticePoint h n
  have he := (hd' (-k) k n).2
  have hw : level (symbolWeight r) 1 ξ ≤ symbolWeight r ξ :=
    mul_le_of_le_one_right (symbolWeight_pos r ξ).le (decay_le _ _)
  change ‖ha.classical.principal.mode k ξ - transposeMode (FourierTable a) h k ξ‖ ≤ _
  rw [transposeMode,← ha.classical.real_mode k ξ,← map_sub,Complex.norm_conj,
    show ξ + latticePoint h k = latticePoint h (n+k) from (lattice_add _ _ _).symm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (FourierTable a h (-k) ξ) _).trans
  rw [norm_sub_rev (FourierTable a h (-k) ξ)]
  have hw' : 0 ≤ h * D (-k) * freq k ^ N :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he) ((symbolWeight_temperate d
      ha.positive.le).reduced.pos ξ)
  exact (add_le_add (hb' (-k) ξ) (he.trans (mul_le_mul_of_nonneg_left hw hw'))).trans_eq
    (by unfold ξ; ring)

end BroadEstimates
end BerryTabor.Toroidal.FourierLocal
