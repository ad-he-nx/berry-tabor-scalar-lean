module

public import BerryTabor.ClassicalRealization

@[expose] public section


/-! # The Poisson and spacing laws from complete classical symbols on a closed manifold -/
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
    (C : ClassicalRule F.cotangent)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))

include ho hw in
theorem classical_borel :
    BerryTabor.Prevalent Hamiltonian.vary (fun f : T.Hamiltonian =>
      T.Regular f.val ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile f.val i) y).det ≠ 0) ∧
      ∀ q : Operators m, C.Realizes f.val q →
        Prediction F.phaseVolume W f.val q (n+2) ∧ Spacings F.phaseVolume W f.val q (n+2)) := by
  obtain ⟨B,hB,hp,ht⟩ := F.borel T C.truncate ho hw
  refine ⟨B,hB,?_,ht⟩
  intro f hf
  obtain ⟨hr,hd,hq⟩ := hp f hf
  exact ⟨hr,hd,fun q ha => hq q ha.finite.joint⟩

include ho hw hc

theorem classical (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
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
          ∀ q : Operators m, C.Realizes H q →
            Prediction F.phaseVolume W H q (n+2) ∧ Spacings F.phaseVolume W H q (n+2) := by
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := F.end_to_end T C.truncate ho hw hc U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f hf] with v hv
  obtain ⟨hc',hi,hr,hd,he,hq⟩ := hv
  exact ⟨hc',hi,hr,hd,he,fun q ha => hq q ha.finite⟩

theorem classical_fixed (Q : (F.Phase → ℝ) → Operators m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : F.Phase → ℝ, T.SmoothInvariant f →
        (∀ v ∈ U, C.Realizes (f + v.val) (Q (f + v.val))) →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          let H := f + v.val
          T.SmoothInvariant H ∧ T.Regular H ∧
          (∀ i, ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
          Prediction F.phaseVolume W H (Q H) (n+2) ∧
          Spacings F.phaseVolume W H (Q H) (n+2) := by
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := F.theorem_one T C.truncate ho hw hc Q U hU
  exact ⟨ν,K,hK,hs,hm,fun f hf ha => hh f hf (fun v hv => (ha v hv).finite)⟩

theorem classical_band (Q : (F.Phase → ℝ) → Operators m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) {a b : ℝ} (f : F.Phase → ℝ)
    (hf : T.SmoothInvariant f) (hs : f ⁻¹' Icc a b ⊆ W)
    (hx : ∃ x, a < f x ∧ f x < b)
    (ha : ∀ v ∈ U, C.Realizes (f + v.val) (Q (f + v.val))) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ᵐ v ∂(ν : Measure T.Variation),
        let H := f + v.val
        let G := phaseSublevel F.phaseVolume H
        H ⁻¹' Icc a b ⊆ W ∧ 0 < F.phaseVolume (H ⁻¹' Icc a b) ∧ G a < G b ∧
        (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) ∧
        ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) →
          Tendsto (fun h => (Z h).size) (𝓝[>] 0) atTop ∧
          Tendsto (fun h => h^(n+2) * (Z h).size) (𝓝[>] 0) (𝓝 (G b - G a)) ∧
          (∀ u w (huw : u < w), G a ≤ u → w ≤ G b →
            Tendsto (fun h => weylOrigin G huw (Z h) (n+2) h)
              (𝓝[>] 0) (𝓝 Poisson.unitLaw)) ∧
          ∀ t : ℝ, 0 ≤ t →
            Tendsto (fun h => Gap.consecutive (Z h) G (h^(n+2)) t)
              (𝓝[>] 0) (𝓝 (Real.exp (-t))) :=
  F.poisson_band T C.truncate ho hw hc Q U hU f hf hs hx fun v hv => (ha v hv).finite

end BerryTabor.Canonical.Unity.PositionAtlas
