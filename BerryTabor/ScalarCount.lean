module

public import BerryTabor.ScalarUnfolded
public import BerryTabor.ScalarLowerCount
public import BerryTabor.DivisionGapLimit

@[expose] public section


/-! # Exact mass convergence in any admissible physical band -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [SecondCountableTopology X] [BorelSpace X]
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    (T : TorusCover μ W P ι) (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)
    {k : ℕ} {N : ℕ} {C : Coefficients P k N} {f : X → ℝ} {a b : ℝ} {q : Operators m}
open Rare.Box (Point)


include h hv in
theorem count_limit (hf : T.SmoothInvariant f) (hr : T.Regular f) (hq : C.JointQuantization f q)
    (hp : Prediction μ W f q (n+2)) (hab : a ≤ b) (hw : f ⁻¹' Icc a b ⊆ W)
    (hm : 0 < μ (f ⁻¹' Icc a b)) {Z : ℝ → Spectrum}
    (hz : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (q h) (Icc a b) (Z h)) :
    Tendsto (fun h : ℝ => h^(n+2) * (Z h).size)
      (𝓝[>] 0) (𝓝 (phaseSublevel μ f b - phaseSublevel μ f a)) := by
  obtain ⟨hl,_,hp'⟩ := hp a b hab hw hm
  obtain ⟨hmem,hup⟩ := T.count_bound h hv hf hr hq hab hw hm hz
  have ht := hp' Z hz _ _ hl le_rfl le_rfl
  exact tendsto_order.mpr ⟨fun _ hc =>
    Gap.lower_count hl (Gap.length_limit hl hmem ht) hc,hup⟩

end BerryTabor.Canonical.Unity.TorusCover
