module

public import BerryTabor.ScalarPoisson

@[expose] public section


/-!
# Scalar theorem for a fixed quantization map

The coefficient rule, operator map and perturbation neighborhood may all
be fixed in advance. The operator is only required to be defined correctly
on the selected translates of that neighborhood. No additional event or
analytic estimate is imposed on the sampled Hamiltonian.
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
theorem fixed_rule (Q : (F.Phase → ℝ) → Operators m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : F.Phase → ℝ, T.SmoothInvariant f →
        (∀ v ∈ U, C.JointQuantization (f + v.val) (Q (f + v.val))) →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          let H := f + v.val
          T.SmoothInvariant H ∧ T.Regular H ∧
          (∀ i, ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile H i) y).det ≠ 0) ∧
          Prediction F.phaseVolume W H (Q H) (n+2) ∧
          Spacings F.phaseVolume W H (Q H) (n+2) := by
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := F.poisson T C ho hw hc U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf ha => ?_⟩
  have h₀ := ha 0 (mem_of_mem_nhds hU)
  rw [Variation.zero_val,add_zero] at h₀
  have hp := h₀.elliptic.proper F.smooth hf.1.continuous
  filter_upwards [hh f hf hp,hm] with v ht hv
  exact ⟨ht.1,ht.2.1,fun i => (ht.2.2.1 i).2.2,ht.2.2.2.2 _ (ha v (hs hv))⟩

end BerryTabor.Canonical.Unity.PositionAtlas
