module

public import BerryTabor.MatchingLocalFourierCover

@[expose] public section


/-!
# Finite star refinement of a chart cover

A transition out of a chosen patch into any intersecting patch must be
defined along the entire closure of the first patch. Two successive
finite subcover extractions arrange this on any compact Hausdorff space.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Topology

variable {M I J : Type} [TopologicalSpace M]

structure StarCover (V : I → Set M) (J : Type) where
  label : J → I
  U : J → Set M
  opened : ∀ i, IsOpen (U i)
  covers : univ ⊆ ⋃ i, U i
  inside : ∀ i, closure (U i) ⊆ V (label i)
  meets : ∀ i j, (U i ∩ U j).Nonempty → closure (U i) ⊆ V (label j)

namespace StarCover
variable [CompactSpace M] [T2Space M]

theorem exists_star (V : I → Set M) (ho : ∀ i, IsOpen (V i))
    (h : ∀ x, ∃ i, x ∈ V i) :
    ∃ t : Finset M, Nonempty (StarCover V t) := by
  classical
  choose κ hκ using h
  choose B hB hxB hiB _ using fun x => exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) (ho (κ x)) (singleton_subset_iff.mpr (hκ x))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover B hB
    (fun x _ => mem_iUnion.mpr ⟨x,hxB x rfl⟩)
  have hc : ∀ x, ∃ j : s, x ∈ B (j : M) := by
    intro x
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  choose k hk using hc
  let W (x : M) (j : s) := if x ∈ closure (B j) then V (κ j) else (closure (B j))ᶜ
  have hw (x : M) (j : s) : IsOpen (W x j) := by
    unfold W
    split
    · exact ho _
    · exact isClosed_closure.isOpen_compl
  have hxw (x : M) (j : s) : x ∈ W x j := by
    unfold W
    split
    · exact hiB _ (by assumption)
    · exact (by assumption : x ∉ closure (B j))
  choose U hU hxU hiU _ using fun x => exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) ((hB (k x)).inter (isOpen_iInter_of_finite (hw x)))
    (singleton_subset_iff.mpr ⟨hk x,mem_iInter.mpr (hxw x)⟩)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hxU x rfl⟩)
  refine ⟨t,⟨{ label := fun x => κ (k x)
               U := fun x => U x
               opened := fun x => hU x
               covers := ?_
               inside := ?_
               meets := ?_ }⟩⟩
  · intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  · intro x y hy
    exact hiB _ (subset_closure (hiU x hy).1)
  · rintro x y ⟨a,ha,hb⟩ z hz
    have hax := mem_iInter.mp (hiU x (subset_closure ha)).2 (k y)
    have hay := (hiU y (subset_closure hb)).1
    have hzx := mem_iInter.mp (hiU x hz).2 (k y)
    unfold W at hax hzx
    split at hax
    · split at hzx <;> exact hzx
    · exact (hax (subset_closure hay)).elim

end StarCover
end BerryTabor.Canonical.Unity
