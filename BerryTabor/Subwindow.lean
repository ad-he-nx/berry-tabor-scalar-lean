module

public import BerryTabor.Subinterval

@[expose] public section


/-! # Every nontrivial interval of unfolded origins comes from an energy window -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology Toroidal
open scoped ENNReal Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}
    {a b c e u v : ℝ} {Y : ℝ → Spectrum} {d : ℕ}

namespace PhaseWindow
variable (V : PhaseWindow μ H a b) (hν : V.band.ν ≪ volume)

include hν


theorem mono : MonotoneOn (phaseSublevel μ H) (Icc a b) := by
  intro x hx y hy hxy
  rw [V.sublevel_eq hx,V.sublevel_eq hy]
  exact (V.band.cumulative hν).mono hxy

theorem reach (h : u ∈ Icc (phaseSublevel μ H a) (phaseSublevel μ H b)) :
    ∃ c ∈ Icc a b, phaseSublevel μ H c = u := by
  rw [V.sublevel_eq (left_mem_Icc.mpr V.ab),V.sublevel_eq (right_mem_Icc.mpr V.ab)] at h
  obtain ⟨x,hx,he,_⟩ := (V.band.cumulative hν).quantile u h.1
  exact ⟨x,hx,(V.sublevel_eq hx).trans (he.trans (min_eq_right h.2))⟩

theorem subwindow (hc : c ∈ Icc a b) (he : e ∈ Icc a b)
    (hu : phaseSublevel μ H c < phaseSublevel μ H e) : PhaseWindow μ H c e := by
  have hh : c < e := lt_of_not_ge fun h => hu.not_ge (V.mono hν he hc h)
  have hfin : μ (H ⁻¹' Icc c e) ≠ ⊤ := measure_ne_top_of_subset
    (preimage_mono (Icc_subset_Icc hc.1 he.2)) V.finite
  have ht : μ (H ⁻¹' Iic c) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ (measure_union_ne_top V.below V.finite)
    intro x hx

    exact (lt_or_ge (H x) a).imp_right fun ha =>
      ⟨ha,(show H x ≤ c from hx).trans hc.2⟩
  refine ⟨V.measurable,hh.le,hfin,?_,measure_ne_top_of_subset (preimage_mono Iio_subset_Iic_self) ht⟩
  have hs : H ⁻¹' Iic e ⊆ H ⁻¹' Iic c ∪ H ⁻¹' Icc c e := by
    intro x hx
    exact (le_or_gt (H x) c).imp_right fun h => ⟨h.le,hx⟩
  have hl := (measureReal_mono hs (measure_union_ne_top ht hfin)).trans
    (measureReal_union_le _ _)
  unfold phaseSublevel at hu
  linarith

end PhaseWindow
end BerryTabor
