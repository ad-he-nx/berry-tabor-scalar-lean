module

public import BerryTabor.RareHadamard
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section


/-! # Vanishing jets under composition, linear operations, and multiplication -/
noncomputable section
namespace BerryTabor.Canonical.Division
open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n m : ℕ} {f g : E → F} {x : E}

def Flat (n : ℕ) (f : E → F) (x : E) : Prop :=
  ∀ j < n, iteratedFDeriv ℝ j f x = 0

namespace Flat

theorem mono (hf : Flat n f x) (h : m ≤ n) : Flat m f x :=
  fun i hi => hf i (lt_of_lt_of_le hi h)

theorem at_zero (hf : Flat n f x) (hn : 0 < n) : f x = 0 := by
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),hf 0 hn,norm_zero]

theorem of_eventually (h : f =ᶠ[𝓝 x] 0) : Flat n f x := by
  intro i _
  rw [(h.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  simp

theorem deriv (hf : Flat n f x) (hm : m < n) : Flat m (fderiv ℝ f) x := by
  intro i hi
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_fderiv,hf (i+1) (by omega),norm_zero]

theorem of_deriv (h : f x = 0) (hd : Flat n (fderiv ℝ f) x) : Flat (n+1) f x := by
  intro i hi
  apply norm_eq_zero.mp
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero,h,norm_zero]
  | succ i => rw [← norm_iteratedFDeriv_fderiv,hd i (by omega),norm_zero]

theorem comp {u : F → G} (hu : Flat n u (f x)) (hs : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f) : Flat n (u ∘ f) x := by
  intro j hj
  let L (i : ℕ) := ‖iteratedFDeriv ℝ i f x‖
  let B := 1 + ∑ i ∈ Finset.range (j+1), L i
  have hb : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hc : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i u (f x)‖ ≤ 0 :=
    fun i hi => by rw [hu i (lt_of_le_of_lt hi hj),norm_zero]
  have hd (i) (hi : 1 ≤ i) (hij : i ≤ j) : L i ≤ B^i := by
    refine le_trans ?_ (le_self_pow₀ hb (by omega))
    exact (Finset.single_le_sum (f := L) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))).trans (le_add_of_nonneg_left zero_le_one)
  apply norm_le_zero_iff.mp
  simpa only [mul_zero,zero_mul] using
    norm_iteratedFDeriv_comp_le hs hf (by simp : (j:ℕ∞ω) ≤ ∞) x hc hd

theorem post (hf : Flat n f x) (hs : ContDiff ℝ ∞ f) (T : F →L[ℝ] G) :
    Flat n (T ∘ f) x := by
  intro j hj
  apply norm_le_zero_iff.mp
  have h := T.norm_iteratedFDeriv_comp_left (x := x) hs.contDiffAt (by simp : (j:ℕ∞ω) ≤ ∞)
  rwa [hf j hj,norm_zero,mul_zero] at h

theorem smul {u : E → ℝ} (hf : Flat n f x) (hs : ContDiff ℝ ∞ f)
    (hu : ContDiff ℝ ∞ u) : Flat n (fun p => u p • f p) x := by
  intro j hj
  apply norm_le_zero_iff.mp
  refine (norm_iteratedFDeriv_smul_le hu hs x (by simp : (j:ℕ∞ω) ≤ ∞)).trans_eq ?_
  exact Finset.sum_eq_zero fun i _ => by rw [hf (j-i) (by omega),norm_zero,mul_zero]

theorem add (hf : Flat n f x) (hg : Flat n g x) (hs : ContDiff ℝ ∞ f)
    (ht : ContDiff ℝ ∞ g) : Flat n (f+g) x := by
  intro j hj
  rw [iteratedFDeriv_add (hs.of_le (by simp)) (ht.of_le (by simp)),Pi.add_apply,
    hf j hj,hg j hj,add_zero]

theorem sum {ι : Type} (s : Finset ι) {a : ι → E → F}
    (hs : ∀ i, ContDiff ℝ ∞ (a i)) (hf : ∀ i, Flat n (a i) x) :
    Flat n (∑ i ∈ s, a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact of_eventually EventuallyEq.rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (hf i).add ih (hs i)
    rw [show ∑ j ∈ s, a j = fun y => ∑ j ∈ s, a j y from funext (fun y => Finset.sum_apply y s a)]
    exact ContDiff.sum fun j _ => hs j

end Flat
end BerryTabor.Canonical.Division
