module

public import BerryTabor.SmoothSection

@[expose] public section


/-! # Localizing a section to a single Euclidean parametrization -/
noncomputable section
namespace BerryTabor
open Set Filter Topology TopologicalSpace IntegralActions
open Rare.Box (Point)
open Manifold
open scoped ContDiff Manifold

variable {b d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Space b) X]
    (e : ℕ → Parametrization b X) (p : X → Point d) (U : Set X) (O : Set (Point d)) (x : X)

structure Slice where
  D : Set (Point d)
  i : ℕ
  a : Point d → Point b
  opened : IsOpen D
  sub : D ⊆ O
  center : x ∈ U → p x ∈ D
  smooth : ContDiffOn ℝ ∞ a D
  maps : MapsTo ((e i).map ∘ a) D U
  right : LeftInvOn p ((e i).map ∘ a) D

theorem exists_slice (he : ∀ x : X, ∃ i, x ∈ (e i).image) (hu : IsOpen U) (ho : IsOpen O)
    (hp : MapsTo p U O) (hs : x ∈ U → IsSubmersionAt 𝓘(ℝ,Space b) 𝓘(ℝ,Point d) ∞ p x) :
    Nonempty (Slice e p U O x) := by
  by_cases hx : x ∈ U
  · obtain ⟨i,hi⟩ := he x
    obtain ⟨g,s,hso,hpx,hgx,hg,hi'⟩ := local_section (hs hx)
    let D := (s ∩ g ⁻¹' (U ∩ (e i).image)) ∩ O
    have hD : D ⊆ s := inter_subset_left.trans inter_subset_left
    have hE (y) (hy : y ∈ D) := (e i).right (g y) hy.1.2.2
    refine ⟨D,i,(e i).inv ∘ g,(hg.continuousOn.isOpen_inter_preimage hso
      (hu.inter (e i).opened)).inter ho,inter_subset_right,
      (fun _ => ⟨⟨hpx,by rw [mem_preimage,hgx]; exact ⟨hx,hi⟩⟩,hp hx⟩),?_,?_,?_⟩
    · exact contMDiffOn_iff_contDiffOn.mp ((e i).inverse.comp (hg.mono hD)
        fun _ hy => hy.1.2.2)
    · intro y hy
      simp only [Function.comp_apply,hE y hy]
      exact hy.1.2.1
    · intro y hy
      simp only [Function.comp_apply,hE y hy]
      exact hi' (hD hy)
  · exact ⟨∅,0,fun _ => 0,isOpen_empty,empty_subset _,fun h => (hx h).elim,
      contDiffOn_const,fun _ h => h.elim,fun _ h => h.elim⟩

end BerryTabor
