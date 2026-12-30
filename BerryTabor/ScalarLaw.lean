module

public import BerryTabor.ScalarPhysical
public import BerryTabor.ScalarProper

@[expose] public section


/-!
# A single transverse law for every background and every eligible quantization

The law lives on the full space of smooth leaf-constant variations with support
in the closed window. No quantization outside the elliptic class is needed.
Compactness of sublevels is derived for the final Hamiltonian. Since a
variation is supported on a fixed compact set this also controls its background.
-/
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

abbrev Operators (m : Measure M) := ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m

def ScalarLaw (A : (X → ℝ) → Operators m → Prop) : Prop :=
  ∀ U : Set T.Variation, U ∈ 𝓝 0 →
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f →
        ∀ᵐ v ∂(ν : Measure T.Variation), ∀ q : Operators m, A (f + v.val) q →
          T.Regular (f + v.val) ∧ Prediction μ W (f + v.val) q (n+2)

theorem ScalarLaw.mono {T : TorusCover μ W P ι} {A B : (X → ℝ) → Operators m → Prop}
    (h : T.ScalarLaw A) (he : ∀ f q, B f q → A f q) : T.ScalarLaw B := by
  intro U hU
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := h U hU
  exact ⟨ν,K,hK,hs,hm,fun f hf => (hh f hf).mono fun _ hv q hq => hv q (he _ q hq)⟩

theorem Variation.background {T : TorusCover μ W P ι}
    (hW : IsCompact (closure W)) (v : T.Variation) {f : X → ℝ} (hf : Continuous f)
    (hp : ∀ a, IsCompact ((f + v.val) ⁻¹' Iic a)) (a : ℝ) : IsCompact (f ⁻¹' Iic a) := by
  refine ((hp a).union hW).of_isClosed_subset (isClosed_Iic.preimage hf) ?_
  intro x hx
  by_cases hw : x ∈ closure W
  · exact Or.inr hw
  have he : v.val x = 0 := by_contra fun h => hw (v.mem.2 (subset_tsupport _ h))
  left
  rwa [mem_preimage,Pi.add_apply,he,add_zero]

end BerryTabor.Canonical.Unity.TorusCover
