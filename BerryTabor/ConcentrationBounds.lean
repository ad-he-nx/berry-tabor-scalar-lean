module

public import BerryTabor.ConcentrationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section


/-!
# Smooth cutoffs at variable scales

For a family indexed by a, the kth derivative bound is uniform up to
a factor D(a)^k. We check the product and composition estimates, including
the derivatives at every point of the transition through the boundary strip.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe

/-- Smooth step, constant outside the open interval (1/4, 1/2). -/
def step (t : ℝ) : ℝ := Real.smoothTransition (4*t - 1)

lemma step_smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma step_zero {t : ℝ} (ht : t ≤ 1/4) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma step_one {t : ℝ} (ht : 1/2 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma step_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedFDeriv ℝ k step t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (step_smooth.continuous_iteratedFDeriv (m := k) (by simp)).norm.continuousOn
  refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have he : ∃ c : ℝ, ‖c‖ ≤ 1 ∧ step =ᶠ[𝓝 t] fun _ => c := by
    rcases lt_or_ge t 0 with h|h
    · refine ⟨0, by simp, ?_⟩
      filter_upwards [gt_mem_nhds h] with z hz
      exact step_zero (by linarith)
    · have h' : 1 < t := lt_of_not_ge (fun hu => ht ⟨h,hu⟩)
      refine ⟨1, by simp, ?_⟩
      filter_upwards [lt_mem_nhds h'] with z hz
      exact step_one (by linarith)
  obtain ⟨c,hc,he⟩ := he
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  apply le_trans _ (le_max_right _ _)
  cases k
  · simpa only [norm_iteratedFDeriv_zero] using hc
  · simp [iteratedFDeriv_succ_const]

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Controlled (D : α → ℝ) (g : α → E → ℝ) : Prop where
  one_le : ∀ a, 1 ≤ D a
  smooth : ∀ a, ContDiff ℝ ∞ (g a)
  estimate : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a x, ‖iteratedFDeriv ℝ k (g a) x‖ ≤ C * D a ^ k

namespace Controlled

variable {D : α → ℝ} {f g : α → E → ℝ}

lemma nonneg (hf : Controlled D f) (a : α) : 0 ≤ D a := zero_le_one.trans (hf.one_le a)

lemma bounded_const (hD : ∀ a, 1 ≤ D a) {v : α → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hv : ∀ a, ‖v a‖ ≤ C) : Controlled D (fun a (_ : E) => v a) where
  one_le := hD
  smooth _ := contDiff_const
  estimate k := by
    refine ⟨C, hc, fun a x => ?_⟩
    cases k
    · simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hv a
    · have := hD a
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

lemma const (hD : ∀ a, 1 ≤ D a) (c : ℝ) :
    Controlled D (fun _ (_ : E) => c) :=
  bounded_const hD (norm_nonneg c) fun _ => le_rfl

lemma of_compact (hD : ∀ a, 1 ≤ D a) {v : E → ℝ} (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport v) : Controlled D (fun _ => v) where
  one_le := hD
  smooth _ := hv
  estimate k := by
    obtain ⟨C,hc,h⟩ := hs.exists_bound_iteratedFDeriv hv k
    exact ⟨C,hc,fun a x => (h k le_rfl x).trans
      (le_mul_of_one_le_right hc (one_le_pow₀ (hD a)))⟩

lemma through (hf : Controlled D f) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ n, ∀ a x, ‖iteratedFDeriv ℝ k (f a) x‖ ≤ C * D a ^ k := by
  choose C hC hc using hf.estimate
  refine ⟨max 1 (∑ k ∈ Finset.range (n+1), C k),le_max_left _ _,fun k hk a x => ?_⟩
  have h : C k ≤ ∑ l ∈ Finset.range (n+1), C l :=
    Finset.single_le_sum (f := C) (fun l _ => hC l) (by simpa using hk)
  exact (hc k a x).trans (mul_le_mul_of_nonneg_right (h.trans (le_max_right _ _))
    (pow_nonneg (hf.nonneg a) _))

lemma sub (hf : Controlled D f) (hg : Controlled D g) :
    Controlled D (fun a x => f a x - g a x) where
  one_le := hf.one_le
  smooth a := (hf.smooth a).sub (hg.smooth a)
  estimate k := by
    obtain ⟨C,hC,hc⟩ := hf.estimate k
    obtain ⟨B,hB,hb⟩ := hg.estimate k
    refine ⟨C+B, add_nonneg hC hB, fun a x => ?_⟩
    change ‖iteratedFDeriv ℝ k (f a - g a) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((hf.smooth a).of_le (by simp)).contDiffAt
      ((hg.smooth a).of_le (by simp)).contDiffAt, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hc a x) (hb a x))

lemma mul (hf : Controlled D f) (hg : Controlled D g) :
    Controlled D (fun a x => f a x * g a x) where
  one_le := hf.one_le
  smooth a := (hf.smooth a).mul (hg.smooth a)
  estimate k := by
    choose C hC hc using hf.estimate
    choose B hB hb using hg.estimate
    refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)* C i * B (k-i),
      Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hC i)) (hB _)),
      fun a x => ?_⟩
    apply (norm_iteratedFDeriv_mul_le (hf.smooth a) (hg.smooth a) x (n := k) (by simp)).trans
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (hc i a x) (Nat.cast_nonneg (k.choose i)))
      (hb (k-i) a x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        ((norm_nonneg _).trans (hc i a x)))).trans
    have he : D a^i * D a^(k-i) = D a^k := by
      rw [← pow_add, Nat.add_sub_of_le (by simpa using hi)]
    rw [← he]
    exact le_of_eq (by ring)

lemma prod {β : Type*} (s : Finset β) {v : β → α → E → ℝ}
    (hD : ∀ a, 1 ≤ D a) (hv : ∀ i, Controlled D (v i)) :
    Controlled D (fun a x => ∏ i ∈ s, v i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (E := E) hD 1)
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (hv i).mul ih

lemma branch (hf : Controlled D f) (hg : Controlled D g) (p : α → Prop)
    [DecidablePred p] : Controlled D (fun a => if p a then f a else g a) where
  one_le := hf.one_le
  smooth a := by split <;> first | exact hf.smooth a | exact hg.smooth a
  estimate k := by
    obtain ⟨C,hC,hc⟩ := hf.estimate k
    obtain ⟨B,hB,hb⟩ := hg.estimate k
    refine ⟨max C B, hC.trans (le_max_left _ _), fun a x => ?_⟩
    split
    · exact (hc a x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hf.nonneg a) _))
    · exact (hb a x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (hf.nonneg a) _))

/-- Composing a uniformly controlled family with the smooth step at scale D. -/
lemma transition (hD : ∀ a, 1 ≤ D a) (hf : Controlled (fun _ => 1) f) :
    Controlled D (fun a x => step (D a * f a x)) where
  one_le := hD
  smooth a := step_smooth.comp (contDiff_const.mul (hf.smooth a))
  estimate k := by
    choose A hA ha using step_bound
    let C := ∑ i ∈ Finset.range (k+1), A i
    have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hA i)
    obtain ⟨B,hB,hb⟩ := hf.through k
    refine ⟨(k.factorial : ℝ) * C * B^k, by positivity, fun a x => ?_⟩
    rw [mul_assoc, ← mul_pow]
    refine norm_iteratedFDeriv_comp_le (f := D a • f a) step_smooth
      ((hf.smooth a).const_smul (D a)) (by simp) x ?_ ?_
    · intro i hi
      exact (ha i _).trans (Finset.single_le_sum (f := A) (fun l _ => hA l) (by simpa using hi))
    · intro i hi hik
      have hd := hD a
      rw [iteratedFDeriv_const_smul_apply ((hf.smooth a).of_le (by simp)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (zero_le_one.trans hd)]
      have hh := hb i hik a x
      simp only [one_pow,mul_one] at hh
      apply (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hd)).trans
      rw [mul_comm (D a) B]
      exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le hB hd) (by omega)

end Controlled

end BerryTabor.Probe
