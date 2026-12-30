module

public import BerryTabor.ScalarHomeomorphism

@[expose] public section


/-! # A transverse measure on the physical perturbation space -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X]
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    (T : TorusCover μ W P ι) (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)
    {k : ℕ} {N : ℕ} (C : Coefficients P k N)
open Rare.Box (Point)


include h hv in
theorem physical [Nonempty T.Index] (hW : IsCompact (closure W))
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f → (∀ a, IsCompact (f ⁻¹' Iic a)) →
        ∀ᵐ v ∂(ν : Measure T.Variation),
          T.Regular (f + v.val) ∧
          ∀ q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
            (∀ᶠ a : ℝ in 𝓝[>] 0, IsSelfAdjoint (q a)) →
            LocalFourier μ (f + v.val) q (n+2) →
            C.Equation (f + v.val) q →
              Prediction μ W (f + v.val) q (n+2) := by
  let e := T.identify h hv
  have he : e 0 = 0 := T.unpack_zero h hv
  have hu : e ⁻¹' U ∈ 𝓝 0 := e.continuous.continuousAt.preimage_mem_nhds (he.symm ▸ hU)
  obtain ⟨ν,K,hK,hs,hm,-,hh⟩ := T.transverse h hv C.rule hW _ hu
  have hb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  refine ⟨ν.map e,e '' K,hK.image e.continuous,image_subset_iff.mpr hs,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,hb.ae_map_iff]
    exact hm.mono fun _ hr => mem_image_of_mem e hr
  intro f hf hp
  rw [ProbabilityMeasure.toMeasure_map,hb.ae_map_iff]
  filter_upwards [hh f hf hp] with v ht
  exact ⟨T.regular_original h hv ht.1,fun q hq hb he =>
    ht.2 q hq he.smooth hb he.realizes⟩

end BerryTabor.Canonical.Unity.TorusCover
