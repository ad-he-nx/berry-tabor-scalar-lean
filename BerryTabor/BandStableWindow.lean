module

public import BerryTabor.BandStable

@[expose] public section


/-! # A common positive phase volume for a fixed band -/

noncomputable section
namespace BerryTabor.Canonical.Unity.PositionAtlas
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Toroidal TorusCover
open scoped ContDiff ENNReal
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {ι : Type*}
    [CompactSpace M]
    (F : PositionAtlas m (n+2) I) {W : Set F.Phase}
    (T : TorusCover F.phaseVolume W F.cotangent ι)
    {k N : ℕ} (C : Coefficients F.cotangent k N)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))

include ho hc in
theorem stable_band (U : Set T.Variation) (hU : U ∈ 𝓝 0)
    {a b : ℝ} {f : F.Phase → ℝ} (hf : Continuous f)
    (hs : f ⁻¹' Icc a b ⊆ W) (hx : ∃ x, a < f x ∧ f x < b) :
    ∃ V ∈ 𝓝 (0 : T.Variation), V ⊆ U ∧
      ∃ c : ℝ≥0∞, 0 < c ∧ ∀ v ∈ V,
        let H := f + v.val
        H ⁻¹' Icc a b ⊆ W ∧ c ≤ F.phaseVolume (H ⁻¹' Ioo a b) ∧
          0 < F.phaseVolume (H ⁻¹' Icc a b) ∧ F.phaseVolume (H ⁻¹' Icc a b) < ⊤ := by
  obtain ⟨D,hd,hn,hv⟩ := Variation.common_inside T hf isOpen_Ioo
    (show ∃ x, f x ∈ Ioo a b from hx)
  have hc' := Variation.confined T ho hc hf isClosed_Icc hs
  have hp := hd.measure_pos F.phaseVolume hn
  refine ⟨U ∩ _,inter_mem hU (hc'.and hv),inter_subset_left,_,hp,?_⟩
  intro v hv'
  obtain ⟨_,hs',hv'⟩ := hv'
  exact ⟨hs',measure_mono hv',
    hp.trans_le (measure_mono (hv'.trans (preimage_mono Ioo_subset_Icc_self))),
    (measure_mono (hs'.trans subset_closure)).trans_lt hc.measure_lt_top⟩

end BerryTabor.Canonical.Unity.PositionAtlas
