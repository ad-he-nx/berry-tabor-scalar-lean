module

public import BerryTabor.RareBox
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Uniform face and missing-volume bounds

The count bound on the number of ambient cubes controls the total
discrepancy on all cores. The radius r may be a common upper bound for
the cores in several charts.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare.Box

lemma power_gap {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (n : ℕ) :
    x^(n+1) - y^(n+1) ≤ ((n : ℝ)+1) * x^n * (x-y) := by
  have hp := hy.trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = x * (x^(n+1) - y^(n+1)) + y^(n+1) * (x-y) := by ring
      _ ≤ x * (((n : ℝ)+1) * x^n * (x-y)) + x^(n+1) * (x-y) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hp)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hx _) (sub_nonneg.mpr hx))
      _ = _ := by push_cast; ring

variable {I Q : Type*} {n : ℕ} {s : Finset I} {h r t V : ℝ}

lemma Patch.face_single (P : Patch I s (n+1) h t) (hh : 0 < h) (hr : h ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ r) :
    (∑ i ∈ s, |h^(n+1) - volume.real (P.clipped i)|) ≤
      ((n : ℝ)+1) * (3*r)^n * h := by
  refine (P.face hh ht).trans ?_
  have h1 := power_gap ht (le_add_of_nonneg_right hh.le) n
  rw [add_sub_cancel_left] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg ht hh.le) (show t + h ≤ 3*r by linarith) n)
    (by positivity)) hh.le)

lemma Patch.uncovered_single (P : Patch I s (n+1) h t) (hh : 0 < h) (ht : h ≤ t)
    (ht' : t ≤ r) :
    volume.real (core P.x t \ P.region) ≤ ((n : ℝ)+1) * (3*r)^n * h := by
  refine (P.uncovered hh ht).trans ?_
  have h1 := power_gap (sub_nonneg.mpr ht) (sub_le_self t hh.le) n
  rw [sub_sub_cancel] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hh.le.trans ht) (show t ≤ 3*r by linarith) n)
    (by positivity)) hh.le)

/-- An upper bound for any family of face strips of width at most h. -/
theorem sum_faces [Fintype Q] (f : Q → ℝ) (hh : 0 ≤ h) (hr : 0 < r)
    (hcount : (Fintype.card Q : ℝ) * (3*r)^(n+1) ≤ V)
    (hf : ∀ q, f q ≤ ((n : ℝ)+1) * (3*r)^n * h) :
    (∑ q, f q) ≤ (((n : ℝ)+1) * V) * h / r := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun q _ => hf q).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_div_iff₀ hr]
  calc
    _ = ((n : ℝ)+1) * ((Fintype.card Q : ℝ) * ((3*r)^n * r)) * h := by ring
    _ ≤ _ := by
      have hb : (Fintype.card Q : ℝ) * ((3*r)^n * r) ≤ V := by
        rw [pow_succ] at hcount
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (show r ≤ 3*r by linarith) (by positivity)) (by positivity)).trans hcount
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hh

/-- A family with a common upper bound on the side lengths. -/
structure Patches (I Q : Type*) (active : Q → Finset I) (d : ℕ) (h r : ℝ) where
  side : Q → ℝ
  data : ∀ q, Patch I (active q) d h (side q)
  large : ∀ q, h ≤ side q
  small : ∀ q, side q ≤ r

namespace Patches

variable [Fintype Q] {active : Q → Finset I}
    (P : Patches I Q active (n+1) h r)
    (hh : 0 < h) (hr : h ≤ r) (hcount : (Fintype.card Q : ℝ) * (3*r)^(n+1) ≤ V)

include hh hr hcount in
theorem area : (∑ q, ∑ i ∈ active q, volume.real ((P.data q).clipped i)) ≤ V := by
  have hb (q : Q) := ((P.data q).area hh (hh.le.trans (P.large q))).trans
    (pow_le_pow_left₀ (hh.le.trans (P.large q))
      (show P.side q ≤ 3*r by linarith [P.small q]) (n+1))
  refine (Finset.sum_le_sum (s := Finset.univ) fun q _ => hb q).trans ?_
  simpa using hcount

include hh hr hcount in
theorem faces : (∑ q, ∑ i ∈ active q, |h^(n+1) - volume.real ((P.data q).clipped i)|) ≤
    (((n : ℝ)+1) * V) * h / r :=
  sum_faces _ hh.le (hh.trans_le hr) hcount fun q =>
    (P.data q).face_single hh hr (hh.le.trans (P.large q)) (P.small q)

include hh hr hcount in
theorem uncovered :
    (∑ q, volume.real (core (P.data q).x (P.side q) \ (P.data q).region)) ≤
      (((n : ℝ)+1) * V) * h / r :=
  sum_faces _ hh.le (hh.trans_le hr) hcount fun q =>
    (P.data q).uncovered_single hh (P.large q) (P.small q)

end Patches
end BerryTabor.Rare.Box
