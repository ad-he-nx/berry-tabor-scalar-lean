module

public import BerryTabor.ScalarVector

@[expose] public section


/-! # The variations used in the construction and the full physical function space agree -/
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
    [CompactSpace M]
    (T : TorusCover μ W P ι) (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)
    {k : ℕ} {N : ℕ} (C : Coefficients P k N)
open Rare.Box (Point)

variable [Nonempty T.Index]

def unpack (u : T.Variations h hv) : T.Variation :=
  show ↥T.space from ⟨u.val.val,(T.fields h hv _).mp ⟨u.val,rfl⟩,u.property⟩

def pack (v : T.Variation) : T.Variations h hv :=
  ⟨⟨v.val,((T.liouville h hv).smooth_iff _).mp v.mem.1.1,
    fun x y he => v.mem.1.2 x y ((T.leaf h hv x y).mp he)⟩,v.mem.2⟩

theorem unpack_zero : T.unpack h hv 0 = 0 := by
  apply Variation.ext
  funext x
  let A := (T.liouville h hv).foliation.atlas
  obtain ⟨i,y,rfl⟩ := A.cover x
  exact A.energy_chart 0 i y

theorem continuous_unpack : Continuous (T.unpack h hv) := by
  apply Variation.continuous_iff.mpr
  intro r σ
  have ht := (T.liouville h hv).smooth_plot σ.property
  exact ((T.liouville h hv).foliation.atlas.field_family ht).reparam continuous_subtype_val

theorem continuous_pack : Continuous (T.pack h hv) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.2
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e := Parametrization.family ((n+2)+(n+2)) X i
  exact (Variation.family (T := T) ⟨e.map,e.smooth⟩).joint k

def identify : T.Variations h hv ≃ₜ T.Variation where
  toFun := T.unpack h hv
  invFun := T.pack h hv
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := T.continuous_unpack h hv
  continuous_invFun := T.continuous_pack h hv

end BerryTabor.Canonical.Unity.TorusCover
