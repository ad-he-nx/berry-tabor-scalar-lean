module

public import BerryTabor.ActionVolume

@[expose] public section


/-! # No double counting in a finite collection of disjoint action boxes -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set
open scoped ENNReal
open Rare.Box (Point core)

variable {m d : ℕ}

theorem cells_le {O : ℕ → Set (Point d)} {A : Fin m → Set (Point d)}
    {κ : Fin m → ℕ} (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i, A i ⊆ O (κ i))
    (hd : Pairwise fun i k => κ i = κ k → Disjoint (A i) (A k)) :
    ∑ i, volume (A i) ≤ ∑' j, volume (O j) := by
  let G := fun j i => if κ i = j then A i else ∅
  have he (j) : Pairwise (fun i k => Disjoint (G j i) (G j k)) := by
    intro i k h
    unfold G
    split_ifs with hi hk
    · exact hd h (hi.trans hk.symm)
    all_goals simp
  have hm' (j i) : MeasurableSet (G j i) := by
    unfold G
    split
    · exact hm i
    · exact MeasurableSet.empty
  have hb (j) : ∑' i, volume (G j i) ≤ volume (O j) := by
    rw [← measure_iUnion (he j) (hm' j)]
    apply measure_mono
    refine iUnion_subset fun i => ?_
    unfold G
    split
    · subst j; exact hs i
    · exact empty_subset _
  have hh := ENNReal.tsum_le_tsum hb
  rw [ENNReal.tsum_comm,tsum_fintype] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_single (κ i) (fun j hj => by simp [G,Ne.symm hj])]
  simp [G]

end BerryTabor
