module

public import BerryTabor.DivisionGapOrder

@[expose] public section


/-!
# Consecutive positive gaps correspond to distinct left endpoints

Choose the final occurrence of a repeated left endpoint. This gives
the inverse of the map from the adjacent pairs counted in the tail.
-/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}
variable {n : ℕ} {X : Spectrum} {e : Fin n ≃ X.Label}
    (hm : Monotone (fun i => F (X.level (e i))))

include hm in
theorem start_adjacent (hx : x ∈ starts (values X F) r) :
    ∃ i ∈ adjacent X F e r, listed X F e i = x := by
  obtain ⟨hl,⟨y,hy,hxy⟩,hp⟩ := mem_starts.mp hx
  obtain ⟨j,hj,hj'⟩ := listed_all e hy
  let A := (Finset.range n).filter (fun i => listed X F e i = x)
  have he : A.Nonempty := by
    obtain ⟨l,h₁,h₂⟩ := listed_all e hl
    exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₁,h₂⟩⟩
  let i := A.max' he
  have hi : i ∈ A := A.max'_mem he
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
  have hn := Finset.mem_range.mp h₁
  have hu : i < j := lt_of_not_ge fun h =>
    hxy.not_ge (by simpa only [hj',h₂] using listed_mono hm h hn)
  have hv : i+1 < n := lt_of_le_of_lt hu hj
  have hz : x < listed X F e (i+1) := by
    have hs : x ≤ listed X F e (i+1) := h₂ ▸ listed_mono hm (Nat.le_succ i) hv

    refine hs.lt_of_ne (fun h => ?_)
    have ht : i+1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv,h.symm⟩
    exact (Nat.not_succ_le_self i) (A.le_max' _ ht)
  refine ⟨i,mem_adjacent.mpr ⟨hv,?_⟩,h₂⟩
  rw [h₂]
  exact hp _ (listed_mem hv) hz

include hm in
theorem adjacent_strict (hr : 0 ≤ r) {i j : ℕ} (hi : i ∈ adjacent X F e r)
    (hj : j ∈ adjacent X F e r) (hij : i < j) : listed X F e i < listed X F e j := by
  obtain ⟨-,he⟩ := mem_adjacent.mp hi
  have hn := (mem_adjacent.mp hj).1
  exact (sub_pos.mp (hr.trans_lt he)).trans_le
    (listed_mono hm (show i+1 ≤ j from hij) (by omega))

include hm in
theorem tail_sorted (hr : 0 ≤ r) :
    tail X F r = ((adjacent X F e r).card : ℝ) := by
  have hc : (adjacent X F e r).card = (starts (values X F) r).card := by
    refine Finset.card_bij (fun i _ => listed X F e i)
      (fun _ hi => adjacent_start hm hr hi) ?_ (fun _ hx => by simpa only [exists_prop] using start_adjacent hm hx)
    intro i hi j hj h
    exact le_antisymm (le_of_not_gt (fun hl => (adjacent_strict hm hr hj hi hl).ne h.symm))
      (le_of_not_gt fun hl => (adjacent_strict hm hr hi hj hl).ne h)
  exact congrArg Nat.cast hc.symm

end BerryTabor.Gap
