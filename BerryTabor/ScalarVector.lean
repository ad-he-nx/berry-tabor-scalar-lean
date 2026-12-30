module

public import BerryTabor.ScalarTopology

@[expose] public section


/-! # The topology on variations is a real topological vector space topology -/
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

namespace Variation
variable {T}

instance : IsTopologicalAddGroup T.Variation where
  continuous_add := by
    apply continuous_iff.mpr
    intro r σ
    have hu := family (T := T) σ
    exact (hu.reparam continuous_fst).add (hu.reparam continuous_snd)
  continuous_neg := by
    apply continuous_iff.mpr
    intro r σ
    have hu := family (T := T) σ
    have ht := (Cube.Family.constant (Z := T.Variation)
      (contDiff_const (c := (0:ℝ)) (E := Rare.Box.Point r))).sub hu
    simp only [zero_sub] at ht
    exact ht

instance : ContinuousSMul ℝ T.Variation where
  continuous_smul := by
    apply continuous_iff.mpr
    intro r σ
    exact (Cube.Family.param continuous_fst).smul ((family (T := T) σ).reparam continuous_snd)

theorem realize (f : X → ℝ) :
    (∃ v : T.Variation, v.val = f) ↔ T.SmoothInvariant f ∧ tsupport f ⊆ closure W := by
  constructor
  · rintro ⟨v,rfl⟩
    exact v.mem
  intro hf
  exact ⟨show ↥T.space from ⟨f,hf⟩,rfl⟩

end Variation
end BerryTabor.Canonical.Unity.TorusCover
