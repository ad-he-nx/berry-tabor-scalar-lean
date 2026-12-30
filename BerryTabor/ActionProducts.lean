module

public import BerryTabor.ProductTube

@[expose] public section


/-! # Local action-angle product coordinates with no disjointness assumption -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology TopologicalSpace ActionPartition
open Rare.Box (Point)
open scoped ContDiff ENNReal Classical

variable {b d : ℕ} {ι T : Type*} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {W : Set X} {μ : Measure X} {ν : Measure T}

structure ActionProducts (μ : Measure X) (ν : Measure T) (W : Set X) (ι : Type*) (b d : ℕ) where
  chart : ℕ → Point b → X
  continuous : ∀ i, Continuous (chart i)
  cover : ∀ x, ∃ i y, chart i y = x
  rel : X → X → Prop
  refl : ∀ x, rel x x
  O : ι → Set (Point d)
  U : ι → Set X
  product : ∀ j, U j ≃ₜ (O j × T)
  normalized : ∀ j, MeasurePreserving (product j) (μ.comap Subtype.val) ((volume.comap Subtype.val).prod ν)
  full : (⋃ j, U j) =ᵐ[μ] W
  opened : ∀ j, IsOpen (O j)
  phase_open : ∀ j, IsOpen (U j)
  inside : ∀ j, U j ⊆ W
  leaf : ∀ j (x : U j) y, rel x.val y ↔ ∃ z : U j, z.val = y ∧
    (product j x).1 = (product j z).1
  coords : ∀ i j, ContDiffOn ℝ ∞ (first (product j).toMeasurableEquiv ∘ chart i)
    (chart i ⁻¹' U j)
  index : ι → ℕ
  anchor : ι → Point d → Point b
  smooth : ∀ j, ContDiffOn ℝ ∞ (anchor j) (O j)

  section_eq : ∀ j (x : O j), ∃ θ : T,
    chart (index j) (anchor j x) = ((product j).symm (x,θ)).val
  symm : ∀ x y, rel x y → rel y x

namespace ActionProducts
variable (A : ActionProducts μ ν W ι b d)

def π (j : ι) := first (A.product j).toMeasurableEquiv

theorem fiber (j : ι) (x : X) (hx : x ∈ A.U j) :
    A.rel x (A.chart (A.index j) (A.anchor j (A.π j x))) := by
  let y : A.U j := ⟨x,hx⟩
  let z := (A.product j y).1
  obtain ⟨θ,hθ⟩ := A.section_eq j z
  have he : A.π j x = z.val := first_homeomorph _ y
  rw [he,hθ]
  apply (A.leaf j y _).mpr
  exact ⟨_,rfl,by rw [Homeomorph.apply_symm_apply]⟩

theorem forward (j : ι) (x y : X) (h : A.rel x y) (hx : x ∈ A.U j) :
    y ∈ A.U j ∧ A.π j x = A.π j y := by
  obtain ⟨z,rfl,hz⟩ := (A.leaf j ⟨x,hx⟩ y).mp h
  exact ⟨z.property,(first_homeomorph (A.product j) ⟨x,hx⟩).trans
    ((congrArg Subtype.val hz).trans (first_homeomorph _ z).symm)⟩


variable [IsProbabilityMeasure ν] [CompactSpace T] [T2Space X]

def foliation : Foliation μ W ι b d where
  chart := A.chart
  cover := A.cover
  rel := A.rel
  refl := A.refl
  U := A.U
  O := A.O
  π := A.π
  measurableSet j := (A.phase_open j).measurableSet
  full := A.full
  measurable j := first_measurable _ (A.phase_open j).measurableSet
  projection j := first_projection _ ν (A.phase_open j).measurableSet
    (A.opened j).measurableSet (A.normalized j)
  opened := A.opened
  phase_open i j := (A.phase_open j).preimage (A.continuous i)
  inside := A.inside
  saturated j x y h := ⟨fun hx => (A.forward j x y h hx).1,
    fun hy => (A.forward j y x (A.symm x y h) hy).1⟩
  invariant j x y h hx := (A.forward j x y h hx).2
  coords := A.coords
  closed i j _ hc hs := (compact_tube (A.product j) hc hs).isClosed.preimage (A.continuous i)
  maps j := first_maps _
  index := A.index
  anchor := A.anchor
  smooth := A.smooth
  section_mem j x hx := by
    obtain ⟨θ,hθ⟩ := A.section_eq j ⟨x,hx⟩
    rw [Function.comp_apply,hθ]
    exact ((A.product j).symm (⟨x,hx⟩,θ)).property

  right_inv j x hx := by
    obtain ⟨θ,hθ⟩ := A.section_eq j ⟨x,hx⟩
    change A.π j (A.chart _ (A.anchor _ _)) = _
    rw [hθ,π,first_homeomorph,Homeomorph.apply_symm_apply]
  fiber := A.fiber

end ActionProducts
end BerryTabor
