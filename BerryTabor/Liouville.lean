module

public import BerryTabor.SmoothSlice
public import BerryTabor.FoliationRegular

@[expose] public section


/-! # The regular part of a Liouville fibration

Only the action coordinates are needed. They are proper submersions over
their open bases and their fibers agree in saturated overlaps. The volume
normalization is an equality of measures on the bases. No choice of a
fundamental domain, section, Euclidean parametrization or angle origin is
part of the data. A measurable extension of each projection off its domain
can for example be obtained by declaring it zero.
-/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions MeasureTheory Manifold
open Rare.Box (Point)
open scoped ContDiff ENNReal

variable {b d : ℕ} {ι : Type*} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] {W : Set X} {μ : Measure X}

structure Liouville (μ : Measure X) (W : Set X) (ι : Type*) (b d : ℕ)
    [ChartedSpace (Space b) X] where
  U : ι → Set X
  O : ι → Set (Point d)
  π : ι → X → Point d
  opened : ∀ j, IsOpen (U j)
  base : ∀ j, IsOpen (O j)
  inside : ∀ j, U j ⊆ W
  full : (⋃ j, U j) =ᵐ[μ] W
  maps : ∀ j, MapsTo (π j) (U j) (O j)
  measurable : ∀ j, Measurable (π j)
  volume_eq : ∀ j, (μ.restrict (U j)).map (π j) = volume.restrict (O j)
  submersion : ∀ j x, x ∈ U j → IsSubmersionAt 𝓘(ℝ,Space b) 𝓘(ℝ,Point d) ∞ (π j) x
  proper : ∀ j K, IsCompact K → K ⊆ O j → IsCompact (U j ∩ π j ⁻¹' K)
  overlap : ∀ j k x y, x ∈ U j → y ∈ U j → π j x = π j y → x ∈ U k →
    y ∈ U k ∧ π k x = π k y

namespace Liouville
variable (A : Liouville μ W ι b d)

def Affine : Prop :=
  ∀ j k (x : X), x ∈ A.U j → x ∈ A.U k →
    ∃ (L : Point d ≃L[ℝ] Point d) (v : Point d),
      A.π k =ᶠ[𝓝 x] Probe.Jets.change L v ∘ A.π j

def leaf (x y : X) : Prop :=
  x = y ∨ ∃ j, x ∈ A.U j ∧ y ∈ A.U j ∧ A.π j x = A.π j y

theorem along {x y} (h : A.leaf x y) (k : ι) :
    (x ∈ A.U k ↔ y ∈ A.U k) ∧ (x ∈ A.U k → A.π k x = A.π k y) := by
  rcases h with rfl | ⟨j,hx,hy,h⟩
  · exact ⟨Iff.rfl,fun _ => rfl⟩
  exact ⟨⟨fun z => (A.overlap j k x y hx hy h z).1,
    fun z => (A.overlap j k y x hy hx h.symm z).1⟩,
    fun z => (A.overlap j k x y hx hy h z).2⟩

theorem smooth (j : ι) :
    ContMDiffOn 𝓘(ℝ,Space b) 𝓘(ℝ,Point d) ∞ (A.π j) (A.U j) :=
  fun x hx => (A.submersion j x hx).contMDiffAt.contMDiffWithinAt

end Liouville
end BerryTabor
