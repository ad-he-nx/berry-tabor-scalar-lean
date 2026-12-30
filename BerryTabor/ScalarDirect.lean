module

public import BerryTabor.ScalarActionHessian
public import BerryTabor.ScalarLaw

@[expose] public section


/-! # The unbundled conclusions for the eigenvalue process and the actual action functions -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    (T : TorusCover μ W P ι)
open Rare.Box (Point)

variable {A : (X → ℝ) → Operators m → Prop}
    [BorelSpace X] [CompactSpace M] {T}
    (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)

include h hv in
theorem ScalarLaw.direct (hs : T.ScalarLaw A) (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f →
        ∀ᵐ v ∂(ν : Measure T.Variation), ∀ q : Operators m, A (f + v.val) q →
          (∀ i, ContDiffOn ℝ ∞ (T.profile (f + v.val) i) (T.Domain i) ∧
            (∀ x ∈ range (T.A i).phase,
              (f + v.val) x = T.profile (f + v.val) i ((T.A i).action x)) ∧
            ∀ᵐ y ∂volume.restrict (T.Domain i),
              (Probe.Jets.hessian (T.profile (f + v.val) i) y).det ≠ 0) ∧
          Prediction μ W (f + v.val) q (n+2) := by
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := hs U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f hf] with v ht
  intro q hq
  obtain ⟨hr,hp⟩ := ht q hq
  have hi := v.add_invariant hf
  exact ⟨fun i => ⟨profile_smooth h hi i,fun _ hx => profile_eq hi hx,
    T.action_hessian h hv hi hr i⟩,hp⟩

omit [BorelSpace X] [CompactSpace M] in
theorem ScalarLaw.fixed (hs : T.ScalarLaw A) (Q : (X → ℝ) → Operators m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f →
        (∀ v ∈ U, A (f + v.val) (Q (f + v.val))) →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          T.Regular (f + v.val) ∧ Prediction μ W (f + v.val) (Q (f + v.val)) (n+2) := by
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := hs U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf ha => ?_⟩
  filter_upwards [hh f hf,hm] with v ht hv
  exact ht _ (ha v (hs hv))

end BerryTabor.Canonical.Unity.TorusCover
