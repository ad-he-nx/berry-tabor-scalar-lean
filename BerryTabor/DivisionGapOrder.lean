module

public import BerryTabor.DivisionGapLaw
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section


/-! # Sorted unfolded values with multiplicity -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

variable {n : ℕ} {X : Spectrum}

def ordering (X : Spectrum) (F : ℝ → ℝ) :
    Fin (Fintype.card X.Label) ≃ X.Label :=
  let e := (Fintype.equivFin X.Label).symm
  (Tuple.sort (fun i => F (X.level (e i)))).trans e

theorem ordering_mono (X : Spectrum) (F : ℝ → ℝ) :
    Monotone (fun i => F (X.level (ordering X F i))) :=
  Tuple.monotone_sort (fun i => F (X.level ((Fintype.equivFin X.Label).symm i)))

def listed (X : Spectrum) (F : ℝ → ℝ) (e : Fin n ≃ X.Label) (i : ℕ) :=
  if hi : i < n then F (X.level (e ⟨i,hi⟩)) else 0

def adjacent (X : Spectrum) (F : ℝ → ℝ) (e : Fin n ≃ X.Label) (r : ℝ) :=
  (Finset.range (n-1)).filter (fun i => r < listed X F e (i+1) - listed X F e i)

variable {e : Fin n ≃ X.Label}
    (hm : Monotone (fun i => F (X.level (e i))))

theorem listed_mem {i : ℕ} (hi : i < n) :
    listed X F e i ∈ values X F := by
  rw [mem_values,listed,dite_eq_left hi]
  exact ⟨_,rfl⟩

theorem listed_all (e : Fin n ≃ X.Label) {x : ℝ} (hx : x ∈ values X F) :
    ∃ i < n, listed X F e i = x := by
  obtain ⟨z,rfl⟩ := mem_values.mp hx
  exact ⟨_,(e.symm z).isLt,by simp [listed]⟩


include hm in
theorem listed_mono {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    listed X F e i ≤ listed X F e j := by
  rw [listed,listed,dite_eq_left (hij.trans_lt hj),dite_eq_left hj]
  exact hm (Fin.mk_le_mk.mpr hij)

theorem mem_adjacent {i : ℕ} :
    i ∈ adjacent X F e r ↔ i+1 < n ∧ r < listed X F e (i+1) - listed X F e i := by
  simp only [adjacent,Finset.mem_filter,Finset.mem_range]
  exact and_congr_left' (by omega)

include hm in
theorem adjacent_start (hr : 0 ≤ r) {i : ℕ} (hi : i ∈ adjacent X F e r) :
    listed X F e i ∈ starts (values X F) r := by
  obtain ⟨hl,hh⟩ := mem_adjacent.mp hi
  refine mem_starts.mpr ⟨listed_mem (by omega),⟨_,listed_mem hl,by linarith⟩,?_⟩
  intro y hy he
  obtain ⟨j,hj,rfl⟩ := listed_all e hy
  have hh' : i+1 ≤ j := Nat.lt_of_not_ge (fun h => he.not_ge (listed_mono hm h (by omega)))
  linarith [listed_mono hm hh' hj]

end BerryTabor.Gap
