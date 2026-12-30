module

public import BerryTabor.ScalarCount
public import BerryTabor.DivisionGapSorted

@[expose] public section


/-! # The Weyl count and consecutive spacings in physical spectral bands -/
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


def Spacings (μ : Measure X) (W : Set X) (f : X → ℝ) (q : Operators m) (d : ℕ) :=
  ∀ a b : ℝ, a ≤ b → f ⁻¹' Icc a b ⊆ W → 0 < μ (f ⁻¹' Icc a b) →
    ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (q h) (Icc a b) (Z h)) →
      let F := phaseSublevel μ f
      Tendsto (fun h : ℝ => h^d * (Z h).size) (𝓝[>] 0) (𝓝 (F b - F a)) ∧
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun h : ℝ => Gap.consecutive (Z h) F (h^d) t)
          (𝓝[>] 0) (𝓝 (Real.exp (-t)))

include h hv in
theorem spacings (hf : T.SmoothInvariant f) (hr : T.Regular f) (hq : C.JointQuantization f q)
    (hp : Prediction μ W f q (n+2)) : Spacings μ W f q (n+2) := by
  intro a b hab hw hm Z hz
  obtain ⟨hl,_,hp'⟩ := hp a b hab hw hm
  obtain ⟨hmem,-⟩ := T.count_bound h hv hf hr hq hab hw hm hz
  have ht := hp' Z hz _ _ hl le_rfl le_rfl
  have hc := T.count_limit h hv hf hr hq hp hab hw hm hz
  exact ⟨hc,Gap.sorted hl hmem ht hc⟩

end BerryTabor.Canonical.Unity.TorusCover
