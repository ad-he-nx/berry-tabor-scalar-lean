module

public import BerryTabor.ConcentrationUnit

@[expose] public section


/-!
# Counting shifted grids and a smaller common cube

At scale h the normalized count of a full patch of side r is between
(r-h)^d and (r+h)^d. The inequalities include boundary sites, and the
bounds are independent of the shift.
-/

noncomputable section

namespace BerryTabor.Rare.Box

open MeasureTheory Set

variable {d : ℕ} {h : ℝ}

namespace Patch

variable {A : Type*} {s : Finset A} {r : ℝ} (P : Patch A s d h r)

include P in
theorem card_upper (hh : 0 < h) (hr : 0 ≤ r) :
    h^d * (s.card : ℝ) ≤ (r+h)^d := by
  have he : h^d * (s.card : ℝ) - ∑ i ∈ s, volume.real (P.clipped i) ≤ (r+h)^d - r^d := by
    refine le_trans ?_ (P.face hh hr)
    have hc : h^d * (s.card : ℝ) = ∑ _i ∈ s, h^d := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    rw [hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun _ _ => le_abs_self _)
  linarith only [he,P.area hh hr]

include P in
theorem card_lower (hh : 0 < h) (hr : h ≤ r) :
    (r-h)^d ≤ h^d * (s.card : ℝ) := by
  rw [← core_volume (shift P.x h) (sub_nonneg.mpr hr)]
  refine (measureReal_mono (P.interior hh)
    (measure_ne_top_of_subset P.region_subset (core_finite _ _).ne)).trans ?_
  rw [P.region_volume hh]
  have hc : h^d * (s.card : ℝ) = ∑ _i ∈ s, h^d := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [hc]
  exact Finset.sum_le_sum fun i _ =>
    (measureReal_mono inter_subset_left (tile_finite _ _).ne).trans_eq
      (tile_volume (P.point i) hh.le)

end Patch

namespace UnitGrid

theorem size_upper (H : Point d → ℝ) (hh : 0 < h) (u : Shift d) :
    h^d * (spectrum H h u).size ≤ (1+h)^d := by
  change h^d * (Fintype.card ↥(all h u) : ℝ) ≤ _
  rw [Fintype.card_coe]
  exact (all_patch hh u).card_upper hh zero_le_one

theorem size_lower (H : Point d → ℝ) (hh : 0 < h) (hh' : h ≤ 1) (u : Shift d) :
    (1-h)^d ≤ h^d * (spectrum H h u).size := by
  change _ ≤ h^d * (Fintype.card ↥(all h u) : ℝ)
  rw [Fintype.card_coe]
  exact (all_patch hh u).card_lower hh hh'

/-- The anchor cube is shrunk by t along each of its faces. -/
def inner (d : ℕ) (t : ℝ) : Set (Point d) := core (shift 0 t) (1-2*t)

lemma mem_inner {t : ℝ} {x : Point d} :
    x ∈ inner d t ↔ (∀ k, t ≤ x k) ∧ (∀ k, x k ≤ 1-t) := by
  simp only [inner,core,mem_Icc,Pi.le_def,shift,Pi.zero_apply,zero_add,
    show t + (1 - 2*t) = 1 - t by ring]

lemma inner_subset {t : ℝ} (ht : 0 ≤ t) : inner d t ⊆ core 0 1 := by
  intro x hx
  obtain ⟨hl,hu⟩ := mem_inner.mp hx
  exact ⟨fun k => ht.trans (hl k), fun k => by simpa [shift] using (hu k).trans (sub_le_self 1 ht)⟩

open scoped Classical in
def middle (t h : ℝ) (u : Shift d) : Finset (I d h) :=
  Finset.univ.filter (fun i => point h u i ∈ inner d t)

@[simp] lemma mem_middle {t : ℝ} {u : Shift d} {i : I d h} :
    i ∈ middle t h u ↔ point h u i ∈ inner d t := by
  classical
  simp [middle]

def middle_patch {t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (u : Shift d) :
    Patch (I d h) (middle t h u) d h (1-2*t) where
  x := shift 0 t
  θ := fun k => (u k : ℝ)
  label := Subtype.val
  inj := Subtype.val_injective.injOn
  inside _ hi := mem_middle.mp hi
  complete z hz := ⟨⟨z,menu hh (inner_subset ht hz)⟩,mem_middle.mpr hz,rfl⟩

end UnitGrid
end BerryTabor.Rare.Box
