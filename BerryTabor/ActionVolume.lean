module

public import BerryTabor.RareFrontier
public import BerryTabor.Volume

@[expose] public section


/-! # Phase volume in a countable union of disjoint action charts

The measure identity on the closed band is the geometric input. Neither
absolute continuity nor null boundary fibers are assumed.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open Rare.Box (Point core partial₀)

variable {d : ℕ} (V : PhaseBand) (O : ℕ → Set (Point d)) (f : ℕ → Point d → ℝ)

def PhaseBand.Projects : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    V.ν s = ∑' j, volume (O j ∩ f j ⁻¹' (s ∩ Icc V.a V.b))

def interiorAction (j : ℕ) := O j ∩ f j ⁻¹' Ioo V.a V.b

variable {V O f}

namespace PhaseBand.Projects
variable [NeZero d] (h : V.Projects O f) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hne : ∀ j, ∀ᵐ x ∂volume.restrict (O j), partial₀ (f j) x ≠ 0)

include h hf hne

theorem interior (s : Set ℝ) (hs : MeasurableSet s) :
    V.ν s = ∑' j, volume (interiorAction V O f j ∩ f j ⁻¹' s) := by
  rw [h s hs]
  apply tsum_congr
  intro j
  have ha := Batch.projection_ac_of_restrict (hf j) (hne j)
  have he : s ∩ Icc V.a V.b =ᵐ[(volume.restrict (O j)).map (f j)] s ∩ Ioo V.a V.b := by
    refine ha.ae_le ?_
    filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a := V.a) (b := V.b)] with x hx
    exact and_congr_right' hx.symm
  have hm := measure_congr he
  rw [Measure.map_apply (hf j).continuous.measurable (hs.inter measurableSet_Icc),
    Measure.map_apply (hf j).continuous.measurable (hs.inter measurableSet_Ioo),
    Measure.restrict_apply ((hf j).continuous.measurable (hs.inter measurableSet_Icc)),
    Measure.restrict_apply ((hf j).continuous.measurable (hs.inter measurableSet_Ioo))] at hm
  rw [inter_comm, hm]
  congr 1
  unfold interiorAction
  rw [preimage_inter]
  exact Set.ext fun _ => by simp only [mem_inter_iff]; tauto

theorem total : V.ν univ = ∑' j, volume (interiorAction V O f j) := by
  simpa only [preimage_univ,inter_univ] using h.interior hf hne univ MeasurableSet.univ

end PhaseBand.Projects
end BerryTabor
