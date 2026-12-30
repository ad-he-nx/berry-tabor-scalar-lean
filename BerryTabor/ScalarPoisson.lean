module

public import BerryTabor.ScalarBerryTabor
public import BerryTabor.ScalarSpacings

@[expose] public section


/-!
# Prevalence on a closed manifold, with the Weyl count and the spacing law

The measure is independent of the background. The nondegeneracy and
absolute-continuity statements hold even if no operator has been chosen.
The spectral conclusions hold simultaneously for all self-adjoint
quantizations with the prescribed finite expansion.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.PositionAtlas
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Toroidal TorusCover
open scoped ContDiff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {ι : Type*}
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    (F : PositionAtlas m (n+2) I) {W : Set F.Phase}
    (T : TorusCover F.phaseVolume W F.cotangent ι)
    {k N : ℕ} (C : Coefficients F.cotangent k N)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))


include ho hw hc in
theorem poisson (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : F.Phase → ℝ, T.SmoothInvariant f → (∀ a, IsCompact (f ⁻¹' Iic a)) →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          let H := f + v.val
          T.SmoothInvariant H ∧ T.Regular H ∧
          (∀ i, ContDiffOn ℝ ∞ (T.profile H i) (T.Domain i) ∧
            (∀ x ∈ range (T.A i).phase, H x = T.profile H i ((T.A i).action x)) ∧
            ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
          (∀ S : Set ℝ, MeasurableSet S → volume S = 0 →
            F.phaseVolume ((H ⁻¹' S) ∩ W) = 0) ∧
          ∀ q : Operators m, C.JointQuantization H q →
            Prediction F.phaseVolume W H q (n+2) ∧ Spacings F.phaseVolume W H q (n+2) := by
  let : Nonempty F.Phase := hw.to_subtype.map Subtype.val
  let : Nonempty T.Index := T.nonempty (ho.measure_pos F.phaseVolume hw).ne'
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := T.physical F.smooth F.measured C hc U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf hp => ?_⟩
  filter_upwards [hh f hf hp] with v ht
  have hi := v.add_invariant hf
  have hr := ht.1
  refine ⟨hi,hr,fun i => ⟨profile_smooth F.smooth hi i,fun _ hx => profile_eq hi hx,
    T.action_hessian F.smooth F.measured hi hr i⟩,
    fun _ => T.energy_null F.smooth F.measured hi hr,fun q hq => ?_⟩
  have hl := (hq.full F.smooth F.measured).localFourier hq.self
  have hP := ht.2 q hq.self hl hq.equation
  exact ⟨hP,T.spacings F.smooth F.measured hi hr hq hP⟩

end BerryTabor.Canonical.Unity.PositionAtlas
