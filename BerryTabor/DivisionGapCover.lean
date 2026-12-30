module

public import BerryTabor.WeylOrigin

@[expose] public section


/-!
# Length of the union of intervals ending at the observed levels

The union is insensitive to coincident levels. Each positive
consecutive gap occurs exactly once between distinct levels.
-/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

def hit (s : Finset ℝ) (r : ℝ) := ⋃ x ∈ s, Ioc (x-r) x

theorem mem_hit : u ∈ hit s r ↔ ∃ x ∈ s, x-r < u ∧ u ≤ x := by
  simp only [hit,mem_iUnion,mem_Ioc,exists_prop]

theorem measurable_hit (s : Finset ℝ) (r : ℝ) : MeasurableSet (hit s r) :=
  s.finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_Ioc)

theorem finite_hit (s : Finset ℝ) (r : ℝ) : volume (hit s r) ≠ ∞ := by
  apply ne_of_lt
  exact measure_biUnion_lt_top s.finite_toSet (fun _ _ => measure_Ioc_lt_top)

def length (s : Finset ℝ) (r : ℝ) := volume.real (hit s r)

theorem length_single (x : ℝ) (hr : 0 ≤ r) : length {x} r = r := by
  simp [length,hit,Real.volume_real_Ioc_of_le (sub_le_self x hr)]

theorem add_first (hx : ∀ z ∈ s, x < z) (hy : y ∈ s) (r : ℝ) :
    hit (insert x s) r = hit s r ∪ Ioc (x-r) (min x (y-r)) := by
  ext1 u
  simp only [mem_hit,mem_union,mem_Ioc,le_min_iff,Finset.mem_insert]

  constructor
  · rintro ⟨z,hz,h₁,h₂⟩
    rcases hz with rfl|hz
    · rcases le_or_gt u (y-r) with h|h
      · exact Or.inr ⟨h₁,h₂,h⟩
      · exact Or.inl ⟨y,hy,h,h₂.trans (hx y hy).le⟩
    exact Or.inl ⟨z,hz,h₁,h₂⟩
  · rintro (⟨z,hz,h₁,h₂⟩|⟨h₁,h₂,-⟩)
    · exact ⟨z,Or.inr hz,h₁,h₂⟩
    exact ⟨x,Or.inl rfl,h₁,h₂⟩

theorem length_insert (hx : ∀ z ∈ s, x < z) (hy : y ∈ s) (hm : ∀ z ∈ s, y ≤ z)
    (hr : 0 ≤ r) :
    length (insert x s) r = length s r + min r (y-x) := by
  have hd : Disjoint (hit s r) (Ioc (x-r) (min x (y-r))) := by
    refine disjoint_left.mpr fun u hu hi => ?_
    obtain ⟨z,hz,hz',-⟩ := mem_hit.mp hu
    exact (hi.2.trans (min_le_right _ _)).not_gt
      (lt_of_le_of_lt (by linarith [hm z hz]) hz')
  have he : x-r ≤ min x (y-r) := le_min (by linarith) (by linarith [hx y hy])
  rw [length,length,add_first hx hy,measureReal_union hd measurableSet_Ioc (finite_hit s r) measure_Ioc_lt_top.ne,
    Real.volume_real_Ioc_of_le he]
  congr 1
  cases le_total x (y-r) with
  | inl h => rw [min_eq_left h,min_eq_left (show r ≤ y-x by linarith)]; ring
  | inr h => rw [min_eq_right h,min_eq_right (show y-x ≤ r by linarith)]; ring

end BerryTabor.Gap
