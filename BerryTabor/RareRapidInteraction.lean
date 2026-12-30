module

public import BerryTabor.RareRapidProduct

@[expose] public section


/-!
# Derivative bounds for an interacting pair of harmonics

Each differentiation with respect to the semiclassical parameter costs
at most a factor of the sum of the frequencies. The bounds remain
uniform in the action and semiclassical parameter.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : J → E → ℂ} {n i : ℕ} {A B : ℝ}

structure Envelope (f : J → E → ℂ) (n : ℕ) (A : ℝ) : Prop where
  good : Good f
  nonneg : 0 ≤ A
  bound : ∀ i ≤ n, ∀ j x, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ A

lemma Envelope.mono (ha : Envelope f (n+1) A) : Envelope f n A :=
  ⟨ha.good,ha.nonneg,fun i hi => ha.bound i (by omega)⟩

lemma Envelope.direction (ha : Envelope f (n+1) A) (v : E) (hv : ‖v‖ ≤ B) :
    Envelope (directional f v) n (B*A) := by
  refine ⟨ha.good.directional v,mul_nonneg ((norm_nonneg _).trans hv) ha.nonneg,fun i hi j x => ?_⟩
  have ht := norm_iteratedFDeriv_clm_apply_const (x := x) (c := v)
    ((ha.good.smooth j).fderiv_right (m := ∞) (by simp)).contDiffAt (by simp : (i : ℕ∞ω) ≤ ∞)
  rw [norm_iteratedFDeriv_fderiv] at ht
  exact ht.trans (mul_le_mul hv (ha.bound _ (by omega) _ _) (norm_nonneg _)
    ((norm_nonneg _).trans hv))

lemma smooth_interaction (hf : Good f) (hg : Good g) (k l : E) (h : ℝ) (i : ℕ) (j : J) :
    ContDiff ℝ ∞ (interaction i f g k l h j) := by
  induction i generalizing f g with
  | zero =>
    have h₁ : ContDiff ℝ ∞ (fun x : E => x+(h/2) • l) := by fun_prop
    have h₂ : ContDiff ℝ ∞ (fun x : E => x-(h/2) • k) := by fun_prop
    exact ((hf.smooth j).comp h₁).mul ((hg.smooth j).comp h₂)
  | succ i ih =>
    exact (ih (hf.directional _) hg).add (ih hf (hg.directional _))

def binomial (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n+1), (n.choose m : ℝ)

lemma binomial_nonneg (n : ℕ) : 0 ≤ binomial n :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem interaction_le (n i : ℕ) (ha : Envelope f (n+i) A) (hb : Envelope g (n+i) B)
    (k l : E) (h : ℝ) (j : J) (x : E) :
    ‖iteratedFDeriv ℝ n (interaction i f g k l h j) x‖ ≤
      binomial n * A * B * (‖k‖+‖l‖)^i := by
  induction i generalizing f g A B with
  | zero =>
    have h₁ : ContDiff ℝ ∞ (fun x : E => f j (x + (h/2) • l)) :=
      (ha.good.smooth j).comp (contDiff_id.add contDiff_const)
    have h₂ : ContDiff ℝ ∞ (fun x : E => g j (x + -((h/2) • k))) :=
      (hb.good.smooth j).comp (contDiff_id.add contDiff_const)
    rw [interaction,show convolution f g k l h j =
      fun x => f j (x + (h/2) • l) * g j (x + -((h/2) • k)) by
        funext x; rw [convolution,sub_eq_add_neg],pow_zero,mul_one]
    apply (norm_iteratedFDeriv_mul_le h₁ h₂ x (by simp : (n : ℕ∞ω) ≤ ∞)).trans
    rw [binomial,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [iteratedFDeriv_comp_add_right,iteratedFDeriv_comp_add_right]
    have hm' := Finset.mem_range.mp hm
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha.bound _ (by omega) _ _)
      (Nat.cast_nonneg _)) (hb.bound _ (by omega) _ _) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) ha.nonneg)
  | succ i ih =>
    have hl : ‖(1/2 : ℝ) • l‖ ≤ ‖l‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    have hk : ‖-((1/2 : ℝ) • k)‖ ≤ ‖k‖ := by
      rw [norm_neg,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    have ha' := ha.direction _ hl
    have hb' := hb.direction _ hk
    rw [interaction,Pi.add_apply,Pi.add_apply,iteratedFDeriv_add_apply
      ((smooth_interaction ha'.good hb.good k l h i j).of_le (by simp)).contDiffAt
      ((smooth_interaction ha.good hb'.good k l h i j).of_le (by simp)).contDiffAt]
    refine ((norm_add_le _ _).trans (add_le_add (ih ha' hb.mono)
      (ih ha.mono hb'))).trans_eq ?_
    rw [pow_succ]
    ring

end BerryTabor.Toroidal.RapidModes
