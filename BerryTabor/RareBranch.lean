module

public import BerryTabor.RareDensity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-!
# One-dimensional inverse branches on a closed interval

The inverse is extended constantly beyond the two endpoint values. This
gives estimates valid even for energies crossing the edge of a range.
The coordinate is oriented so that the derivative is positive.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

/-- A differentiable level function on one coefficient or action interval. -/
structure Branch (a b m : ℝ) where
  f : ℝ → ℝ
  J : ℝ → ℝ
  endpoints : a ≤ b
  pos : 0 < m
  derivative : ∀ x ∈ Icc a b, HasDerivAt f (J x) x
  lower : ∀ x ∈ Icc a b, m ≤ J x

namespace Branch

variable {a b m : ℝ} (B : Branch a b m)

lemma cont : ContinuousOn B.f (Icc a b) :=
  fun x hx => (B.derivative x hx).continuousAt.continuousWithinAt

lemma slope {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    m * (y - x) ≤ B.f y - B.f x := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv B.cont ?_ ?_ x hx y hy hxy
  · exact fun z hz => (B.derivative z (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(B.derivative z (interior_subset hz)).deriv]
    exact B.lower z (interior_subset hz)

lemma mono : StrictMonoOn B.f (Icc a b) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((mul_pos B.pos (sub_pos.mpr hxy)).trans_le (B.slope hx hy hxy.le))

lemma order : B.f a ≤ B.f b :=
  B.mono.monotoneOn (left_mem_Icc.mpr B.endpoints) (right_mem_Icc.mpr B.endpoints) B.endpoints

lemma image : B.f '' Icc a b = Icc (B.f a) (B.f b) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc B.endpoints B.cont)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨B.mono.monotoneOn (left_mem_Icc.mpr B.endpoints) hx hx.1,
    B.mono.monotoneOn hx (right_mem_Icc.mpr B.endpoints) hx.2⟩

def inv (e : ℝ) : ℝ := Function.invFunOn B.f (Icc a b) (max (B.f a) (min e (B.f b)))

lemma inv_spec (e : ℝ) : B.inv e ∈ Icc a b ∧ B.f (B.inv e) = max (B.f a) (min e (B.f b)) := by
  have he : max (B.f a) (min e (B.f b)) ∈ B.f '' Icc a b := by
    rw [B.image]
    exact ⟨le_max_left _ _, max_le B.order (min_le_right _ _)⟩
  obtain ⟨x,hx,hxe⟩ := he
  unfold inv
  rw [← hxe, B.mono.injOn.leftInvOn_invFunOn hx]
  exact ⟨hx,rfl⟩

lemma mem (e : ℝ) : B.inv e ∈ Icc a b := (B.inv_spec e).1

lemma inv_apply (x : ℝ) (hx : x ∈ Icc a b) : B.inv (B.f x) = x := by
  have hf : B.f x ∈ Icc (B.f a) (B.f b) := B.image ▸ mem_image_of_mem B.f hx
  unfold inv
  rw [min_eq_left hf.2, max_eq_right hf.1]
  exact B.mono.injOn.leftInvOn_invFunOn hx

lemma inv_before (e : ℝ) (he : e ≤ B.f a) : B.inv e = a := by
  apply B.mono.injOn (B.mem e) (left_mem_Icc.mpr B.endpoints)
  rw [(B.inv_spec e).2, max_eq_left ((min_le_left _ _).trans he)]

lemma inv_after (e : ℝ) (he : B.f b ≤ e) : B.inv e = b := by
  apply B.mono.injOn (B.mem e) (right_mem_Icc.mpr B.endpoints)
  rw [(B.inv_spec e).2, min_eq_right he, max_eq_right B.order]

lemma left_bound (e : ℝ) (hx : a < B.inv e) : B.f (B.inv e) ≤ e := by
  have h : B.f a < e := lt_of_not_ge (fun he => hx.ne' (B.inv_before e he))
  rw [(B.inv_spec e).2]
  exact max_le h.le (min_le_left _ _)

lemma right_bound (e : ℝ) (hx : B.inv e < b) : e ≤ B.f (B.inv e) := by
  have h : e < B.f b := lt_of_not_ge (fun he => hx.ne (B.inv_after e he))
  rw [(B.inv_spec e).2, min_eq_left h.le]
  exact le_max_right _ _

lemma inv_one_side (C : Branch a b m) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ x ∈ Icc a b, |B.f x - C.f x| ≤ δ) (e t : ℝ) :
    m * (B.inv e - C.inv t) ≤ |e-t| + δ := by
  rcases le_or_gt (B.inv e) (C.inv t) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos B.pos.le (sub_nonpos.mpr h)).trans
      (add_nonneg (abs_nonneg _) hδ)
  · have hb := B.left_bound e ((C.mem t).1.trans_lt h)
    have hc := C.right_bound t (h.trans_le (B.mem e).2)
    have he := (abs_le.mp (hf (C.inv t) (C.mem t))).1
    refine (B.slope (C.mem t) (B.mem e) h.le).trans ?_
    linarith only [hb,hc,he,le_abs_self (e-t)]

/-- Simultaneous perturbation of the level function and the target energy. -/
lemma inv_dist (C : Branch a b m) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ x ∈ Icc a b, |B.f x - C.f x| ≤ δ) (e t : ℝ) :
    |B.inv e - C.inv t| ≤ (|e-t| + δ) / m := by
  rw [le_div_iff₀ B.pos, mul_comm, show m * |B.inv e - C.inv t| = |m * (B.inv e - C.inv t)| by
    rw [abs_mul, abs_of_pos B.pos], abs_le]
  have hg (x) (hx : x ∈ Icc a b) : |C.f x - B.f x| ≤ δ := by
    rw [abs_sub_comm]; exact hf x hx
  have hl := C.inv_one_side B hδ hg t e
  rw [abs_sub_comm t e] at hl
  exact ⟨by linarith only [hl], B.inv_one_side C hδ hf e t⟩

lemma inv_lip (e t : ℝ) : |B.inv e - B.inv t| ≤ |e-t| / m := by
  simpa using B.inv_dist B (δ := 0) le_rfl (by simp) e t

lemma inv_cont : Continuous B.inv := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨m⁻¹, inv_nonneg.mpr B.pos.le⟩) ?_).continuous
  intro e t
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ m⁻¹ * |e - t|
  rw [← div_eq_inv_mul]
  exact B.inv_lip e t

end Branch
end BerryTabor.Rare
