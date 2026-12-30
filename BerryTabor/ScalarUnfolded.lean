module

public import BerryTabor.ScalarUpperCount
public import BerryTabor.ScalarJoint
public import BerryTabor.UnityLevelNull

@[expose] public section


/-! # The Weyl estimate in the same normalization as the point process -/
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

open scoped ENNReal

include h hv in
theorem count_bound (hf : T.SmoothInvariant f) (hr : T.Regular f) (hq : C.JointQuantization f q)
    (hab : a ≤ b) (hw : f ⁻¹' Icc a b ⊆ W) (hm : 0 < μ (f ⁻¹' Icc a b))
    {Z : ℝ → Spectrum} (hz : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (q h) (Icc a b) (Z h)) :
    let F := phaseSublevel μ f
    (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, F ((Z h).level i) ∈ Icc (F a) (F b)) ∧
    ∀ c > F b - F a, ∀ᶠ h : ℝ in 𝓝[>] 0, h^(n+2) * (Z h).size < c := by
  let : IsLocallyFiniteMeasure μ := hv.locallyFinite h
  have ht (x : ℝ) : μ (f ⁻¹' Iic x) ≠ ⊤ :=
    (hq.elliptic.proper h hf.1.continuous x).measure_lt_top.ne
  have hc (x y : ℝ) : μ (f ⁻¹' Icc x y) ≠ ⊤ :=
    measure_ne_top_of_subset (preimage_mono Icc_subset_Iic_self) (ht y)
  have V : PhaseWindow μ f a b :=
    ⟨hf.1.continuous.measurable,hab,hc _ _,ENNReal.toReal_pos hm.ne' (hc _ _),
      measure_ne_top_of_subset (preimage_mono Iio_subset_Iic_self) (ht _)⟩
  have ha := T.level_null h hv hf hr a
    ((preimage_mono (singleton_subset_iff.mpr (left_mem_Icc.mpr hab))).trans hw)
  have hl := (hq.full h hv).localFourier hq.self
  exact ⟨V.unfolded_mem hz,hl.unfolded_upper V ha ⟨1,one_pos,hc _ _⟩ hz⟩

end BerryTabor.Canonical.Unity.TorusCover
