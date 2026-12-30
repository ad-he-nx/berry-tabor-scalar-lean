module

public import BerryTabor.BandStableWindow

@[expose] public section


/-!
# Scalar point process and spacings with a prescribed positive-volume band

Fix an initially eligible band with an interior phase point. Small variations
preserve eligibility. The compact support of the law has a common lower bound
on phase volume in the open band.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity.PositionAtlas
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Toroidal TorusCover
open scoped ContDiff ENNReal
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {ι : Type*}
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    (F : PositionAtlas m (n+2) I) {W : Set F.Phase}
    (T : TorusCover F.phaseVolume W F.cotangent ι)
    {k N : ℕ} (C : Coefficients F.cotangent k N)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))

include ho hw hc in
theorem theorem_one_band (Q : (F.Phase → ℝ) → Operators m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) {a b : ℝ} (f : F.Phase → ℝ)
    (hf : T.SmoothInvariant f) (hs : f ⁻¹' Icc a b ⊆ W)
    (hx : ∃ x, a < f x ∧ f x < b)
    (ha : ∀ v ∈ U, C.AsymptoticQuantization (f + v.val) (Q (f + v.val))) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ v ∈ K,
        (f + v.val) ⁻¹' Icc a b ⊆ W ∧ c ≤ F.phaseVolume ((f + v.val) ⁻¹' Ioo a b)) ∧
      ∀ᵐ v ∂(ν : Measure T.Variation),
        let H := f + v.val
        H ⁻¹' Icc a b ⊆ W ∧
        0 < F.phaseVolume (H ⁻¹' Icc a b) ∧ F.phaseVolume (H ⁻¹' Icc a b) < ⊤ ∧
        T.SmoothInvariant H ∧ T.Regular H ∧
        (∀ i, ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
        Prediction F.phaseVolume W H (Q H) (n+2) ∧
        Spacings F.phaseVolume W H (Q H) (n+2) := by
  obtain ⟨V,hV,hsub,c,hc',hv⟩ := F.stable_band T ho hc U hU hf.1.continuous hs hx
  obtain ⟨ν,K,hK,hs',hm,hh⟩ := F.end_to_end T C ho hw hc V hV
  refine ⟨ν,K,hK,hs'.trans hsub,hm,⟨c,hc',fun v h => ?_⟩,?_⟩
  · have hb := hv v (hs' h)
    exact ⟨hb.1,hb.2.1⟩
  filter_upwards [hh f hf,hm] with v ht hm'
  have hb := hv v (hs' hm')
  exact ⟨hb.1,hb.2.2.1,hb.2.2.2,ht.2.1,ht.2.2.1,fun i => (ht.2.2.2.1 i).2.2,
    ht.2.2.2.2.2 _ (ha v (hsub (hs' hm')))⟩

end BerryTabor.Canonical.Unity.PositionAtlas
