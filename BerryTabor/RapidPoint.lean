module

public import BerryTabor.RareRapidInteraction

@[expose] public section


/-! # Joint derivative bounds at a point in the parameter and action space -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology Symbol
open scoped ContDiff

variable {E J Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Y → J → E → ℂ} {n i : ℕ} {A B : ℝ} {j : J} {x : Y × E}

def slice (f : Y → J → E → ℂ) (j : J) (x : Y × E) := f x.1 j x.2

structure At (f : Y → J → E → ℂ) (j : J) (x : Y × E) (n : ℕ) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (slice f j)
  nonneg : 0 ≤ A
  bound : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (slice f j) x‖ ≤ A

lemma At.mono (ha : At f j x (n+1) A) : At f j x n A :=
  ⟨ha.smooth,ha.nonneg,fun i hi => ha.bound i (by omega)⟩

lemma At.direction (ha : At f j x (n+1) A) (v : E) (hv : ‖v‖ ≤ B) :
    At (fun y => directional (f y) v) j x n (B*A) := by
  let L := ContinuousLinearMap.inr ℝ Y E
  have he : slice (fun y => directional (f y) v) j =
      fun p => fderiv ℝ (slice f j) p (0,v) := by
    funext p
    have hu : HasFDerivAt (fun t => (p.1,t)) L p.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)

    exact congrArg (fun T : E →L[ℝ] ℂ => T v)
      ((((ha.smooth.differentiable (by simp)) p).hasFDerivAt.comp p.2 hu).fderiv)
  constructor
  · rw [he]
    exact (ha.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · exact mul_nonneg ((norm_nonneg _).trans hv) ha.nonneg
  intro i hi
  rw [he]
  have ht := norm_iteratedFDeriv_clm_apply_const (x := x) (c := ((0:Y),v))
    (ha.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp : (i : ℕ∞ω) ≤ ∞)
  rw [norm_iteratedFDeriv_fderiv,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at ht
  exact ht.trans (mul_le_mul hv (ha.bound _ (by omega)) (norm_nonneg _)
    ((norm_nonneg _).trans hv))

lemma interaction_at (n i : ℕ) (ha : At f j x (n+i) A) (hb : At g j x (n+i) B)
    (k l : E) :
    ContDiff ℝ ∞ (slice (fun y => interaction i (f y) (g y) k l 0) j) ∧
    ‖iteratedFDeriv ℝ n (slice (fun y => interaction i (f y) (g y) k l 0) j) x‖ ≤
      binomial n * A * B * (‖k‖+‖l‖)^i := by
  induction i generalizing f g A B with
  | zero =>
    simp only [interaction,convolution_zero,pow_zero,mul_one]
    refine ⟨ha.smooth.mul hb.smooth,?_⟩

    apply (norm_iteratedFDeriv_mul_le ha.smooth hb.smooth x (by simp : (n : ℕ∞ω) ≤ ∞)).trans
    rw [binomial,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha.bound _ (by omega))
      (Nat.cast_nonneg _)) (hb.bound _ (by omega)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) ha.nonneg)
  | succ i ih =>
    have hl : ‖(1/2 : ℝ) • l‖ ≤ ‖l‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    have hk : ‖-((1/2 : ℝ) • k)‖ ≤ ‖k‖ := by
      rw [norm_neg,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    obtain ⟨hl',hL⟩ := ih (ha.direction _ hl) hb.mono
    obtain ⟨hk',hK⟩ := ih ha.mono (hb.direction _ hk)
    refine ⟨hl'.add hk',?_⟩
    rw [show slice (fun y => interaction (i+1) (f y) (g y) k l 0) j =
      (slice (fun y => interaction i (directional (f y) ((1/2 : ℝ) • l)) (g y) k l 0) j) +
      (slice (fun y => interaction i (f y) (directional (g y) (-((1/2 : ℝ) • k))) k l 0) j)
        by rfl,iteratedFDeriv_add_apply
         (hl'.of_le (by simp)).contDiffAt (hk'.of_le (by simp)).contDiffAt]
    refine ((norm_add_le _ _).trans (add_le_add hL hK)).trans_eq ?_
    rw [pow_succ]
    ring

end BerryTabor.Toroidal.RapidModes
