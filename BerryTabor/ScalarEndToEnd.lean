module

public import BerryTabor.ScalarPrevalent

@[expose] public section


/-!
# Scalar point processes and spacings for a prevalent set of Hamiltonians

The conclusion is simultaneous over all bands, all realized quantizations
and all choices of eigenvalue labels. The witness works for all translates.
Neither the Borel set nor the perturbation law uses the background.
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


include ho hw in
theorem borel :
    BerryTabor.Prevalent Hamiltonian.vary (fun f : T.Hamiltonian =>
      T.Regular f.val ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile f.val i) y).det ≠ 0) ∧
      ∀ q : Operators m, C.JointQuantization f.val q →
        Prediction F.phaseVolume W f.val q (n+2) ∧ Spacings F.phaseVolume W f.val q (n+2)) := by
  let : Nonempty F.Phase := hw.to_subtype.map Subtype.val
  let : Nonempty T.Index := T.nonempty (ho.measure_pos F.phaseVolume hw).ne'
  exact T.prevalent F.smooth F.measured C

include ho hw hc in
theorem end_to_end (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : F.Phase → ℝ, T.SmoothInvariant f →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          let H := f + v.val
          HasCompactSupport v.val ∧ T.SmoothInvariant H ∧ T.Regular H ∧
          (∀ i, ContDiffOn ℝ ∞ (T.profile H i) (T.Domain i) ∧
            (∀ x ∈ range (T.A i).phase, H x = T.profile H i ((T.A i).action x)) ∧
            ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
          (∀ S : Set ℝ, MeasurableSet S → volume S = 0 →
            F.phaseVolume ((H ⁻¹' S) ∩ W) = 0) ∧
          ∀ q : Operators m, C.AsymptoticQuantization H q →
            Prediction F.phaseVolume W H q (n+2) ∧ Spacings F.phaseVolume W H q (n+2) := by
  obtain ⟨B,-,hp,ht⟩ := F.borel T C ho hw
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := ht U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh ⟨f,hf⟩] with v hv
  obtain ⟨hr,hd,hq⟩ := hp _ hv
  have hi := v.add_invariant hf
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) v.mem.2,hi,hr,
    fun i => ⟨profile_smooth F.smooth hi i,fun _ hx => profile_eq hi hx,hd i⟩,
    fun _ => T.energy_null F.smooth F.measured hi hr,fun q ha => hq q ha.joint⟩

end BerryTabor.Canonical.Unity.PositionAtlas
