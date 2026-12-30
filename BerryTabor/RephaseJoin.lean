module

public import BerryTabor.RephaseCover

@[expose] public section


/-! # Superposition inside one open window -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open scoped ContDiff
open Window.Column

section
variable {d n : ℕ} {q p : E d × E d → E d}
    {t : ℝ} {a : E d × E d} {G : Patch q p a t} {W : Window G}

theorem total_support (u : Fin n → W.Column) :
    tsupport (total u).a ⊆ ⋃ i, tsupport (u i).a := by
  apply closure_minimal _ (isClosed_iUnion_of_finite (fun i => isClosed_tsupport _))
  intro x hx
  by_contra hn
  apply hx
  rw [total_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_contra h
  exact hn (mem_iUnion.mpr ⟨i,subset_closure h⟩)

theorem total_room (u : Fin n → W.Column) (h : ∀ i, W.Room (u i)) : W.Room (total u) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (total_support u hx)
  exact h i x hi

def join (r : W.Column) (u : Fin n → W.Column) := total (Fin.cons r u : Fin (n+1) → W.Column)

theorem join_apply (r : W.Column) (u : Fin n → W.Column) (x : Input d) :
    (join r u).a x = r.a x + ∑ i, (u i).a x := by
  simp only [join,total_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem join_room (r : W.Column) (u : Fin n → W.Column) (hr : W.Room r)
    (hu : ∀ i, W.Room (u i)) : W.Room (join r u) := by
  apply total_room
  intro i
  cases i using Fin.cases with
  | zero => exact hr
  | succ j => simpa only [Fin.cons_succ] using hu j

theorem join_eq {b r : W.Column} {u : Fin n → W.Column}
    (he : ∀ x, b.a x = r.a x + ∑ i, (u i).a x) : b = join r u := by
  have hh : b.a = (join r u).a := funext fun x => (he x).trans (join_apply r u x).symm
  generalize join r u = v at *
  cases b
  cases v
  congr

end

variable {d n : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    {M X : Type} [MeasurableSpace M] {m : Measure M}
    {J : Type} [Fintype J] {B : Cross.Partition m J d X}
    {tube : Set (E d) → Set X} (A : Sources C B tube)

theorem total_inserted (u : Fin n → R.W.Column) (h : ℝ) (I : E d) :
    inserted A R (total u) h I = ∑ i, inserted A R (u i) h I := by
  simp only [inserted,total_vector,map_sum]

theorem join_inserted (r : R.W.Column) (u : Fin n → R.W.Column) (h : ℝ) (I : E d) :
    inserted A R (join r u) h I = inserted A R r h I + ∑ i, inserted A R (u i) h I := by
  simp only [join,total_inserted,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

end BerryTabor.Canonical.Transport.Rephase
