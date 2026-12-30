module

public import BerryTabor.ScalarAsymptoticOperator

@[expose] public section


/-! # The scalar Berry–Tabor theorem for classical asymptotic symbols -/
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


include ho hw hc

theorem asymptotic : T.ScalarLaw C.AsymptoticQuantization :=
  (F.scalar T C ho hw hc).mono fun _ _ hq => hq.joint

theorem tested : T.ScalarLaw C.TestedQuantization :=
  (F.scalar T C ho hw hc).mono fun _ _ hq => hq.joint

theorem theorem_one (Q : (F.Phase → ℝ) → Operators m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : F.Phase → ℝ, T.SmoothInvariant f →
        (∀ v ∈ U, C.AsymptoticQuantization (f + v.val) (Q (f + v.val))) →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          let H := f + v.val
          T.SmoothInvariant H ∧ T.Regular H ∧
          (∀ i, ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
          Prediction F.phaseVolume W H (Q H) (n+2) ∧
          Spacings F.phaseVolume W H (Q H) (n+2) := by
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := F.fixed_rule T C ho hw hc Q U hU
  exact ⟨ν,K,hK,hs,hm,fun f hf ha => hh f hf (fun v hv => (ha v hv).joint)⟩

end BerryTabor.Canonical.Unity.PositionAtlas
