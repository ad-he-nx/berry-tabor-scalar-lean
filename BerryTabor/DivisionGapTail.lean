module

public import BerryTabor.DivisionGapCover

@[expose] public section


/-!
# Consecutive gaps and difference quotients

The filter selects the left end of each strictly positive gap exceeding r.
In a block of repeated levels this is exactly one of the occurrences,
independently of the chosen order among equal levels.
-/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

def starts (s : Finset ℝ) (r : ℝ) : Finset ℝ := s.filter fun x =>
  (∃ y ∈ s, x < y) ∧ ∀ y ∈ s, x < y → r < y-x

def count (s : Finset ℝ) (r : ℝ) : ℝ := (starts s r).card

def values (Z : Spectrum) (F : ℝ → ℝ) := Finset.univ.image fun i => F (Z.level i)

def tail (Z : Spectrum) (F : ℝ → ℝ) (r : ℝ) := count (values Z F) r

theorem mem_starts : x ∈ starts s r ↔ x ∈ s ∧
    (∃ y ∈ s, x < y) ∧ ∀ y ∈ s, x < y → r < y-x := Finset.mem_filter

theorem count_single (x r : ℝ) : count {x} r = 0 := by
  have he : starts {x} r = ∅ := by
    ext z
    simp [mem_starts]; grind
  simp [count,he]

theorem starts_insert (hx : ∀ z ∈ s, x < z) (hy : y ∈ s) (hm : ∀ z ∈ s, y ≤ z)
    (r : ℝ) :
    starts (insert x s) r = if r < y-x then insert x (starts s r) else starts s r := by
  have hxs : x ∉ s := fun h => (hx _ h).false
  have he : x ∈ starts (insert x s) r ↔ r < y-x := by

    rw [mem_starts]
    constructor
    · exact fun hz => hz.2.2 y (Finset.mem_insert_of_mem hy) (hx _ hy)
    · intro hr
      refine ⟨Finset.mem_insert_self _ _,⟨y,Finset.mem_insert_of_mem hy,hx _ hy⟩,?_⟩
      intro z hz h
      have hh := Finset.mem_of_mem_insert_of_ne hz h.ne'
      linarith [hm z hh]
  ext z
  by_cases hz : z = x
  · subst z
    have hm : x ∉ starts s r := fun h => hxs (mem_starts.mp h).1
    by_cases ht : r < y-x <;> simp [he,ht,hm]
  have hh : z ∈ starts (insert x s) r ↔ z ∈ starts s r := by
    rw [mem_starts,mem_starts,Finset.mem_insert,or_iff_right hz]
    refine and_congr_right fun h => ?_
    have hl := (hx z h).not_gt
    simp [Finset.mem_insert,hl]
  split <;> simp [hh,hz]

theorem count_insert (hx : ∀ z ∈ s, x < z) (hy : y ∈ s) (hm : ∀ z ∈ s, y ≤ z)
    (r : ℝ) :
    count (insert x s) r = count s r + if r < y-x then 1 else 0 := by
  have hx' : x ∉ starts s r := fun h => (hx _ (mem_starts.mp h).1).false
  rw [count,count,starts_insert hx hy hm]
  split <;> simp [hx']

end BerryTabor.Gap
