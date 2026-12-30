module

public import BerryTabor.ScalarLaw

@[expose] public section


/-! # The transverse theorem using local elliptic symbols -/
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
theorem of_elliptic (hW : IsCompact (closure W)) (hw : μ W ≠ 0)
    {A : (X → ℝ) → Operators m → Prop}
    (hel : ∀ f q, A f q → C.Elliptic f)
    (hop : ∀ f q, A f q → C.Equation f q ∧ (∀ᶠ a : ℝ in 𝓝[>] 0, IsSelfAdjoint (q a)) ∧
        LocalFourier μ f q (n+2)) :
    T.ScalarLaw A := by
  let : Nonempty T.Index := T.nonempty hw
  intro U hU
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := T.physical h hv C hW U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf => ?_⟩
  by_cases hp : ∀ a, IsCompact (f ⁻¹' Iic a)
  · filter_upwards [hh f hf hp] with v ht
    intro q hq
    obtain ⟨he,hq',hu⟩ := hop _ q hq
    exact ⟨ht.1,ht.2 q hq' hu he⟩
  exact Eventually.of_forall fun v q hq =>
    (hp (v.background hW hf.1.continuous
      ((hel _ q hq).proper h (v.add_invariant hf).1.continuous))).elim

end BerryTabor.Canonical.Unity.TorusCover
