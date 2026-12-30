module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-! # Uniform scalar-product remainders for finite channel expansions

The approximating vectors need no separate operator-norm estimates.
All bounds use the two original physical vectors and the channel errors.
-/
noncomputable section
namespace BerryTabor.ChannelError
open Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem replace_pair {x y u v : Y} {a b c d k ε : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ 1)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (hc : 0 ≤ c)
    (hu : ‖x-u‖ ≤ c*ε) (hv : ‖y-v‖ ≤ d*ε)
    (hk : ‖inner ℂ u v‖ ≤ k*ε) :
    ‖inner ℂ x y‖ ≤ (k + c*b + (a+c)*d)*ε := by
  have hn := (norm_nonneg _).trans hx
  have h : ‖u‖ ≤ a+c := calc
    ‖u‖ ≤ ‖x‖ + ‖u-x‖ := by simpa [add_comm] using norm_add_le (u-x) x
    _ ≤ a+c := by
      rw [norm_sub_rev u x]
      exact add_le_add hx (hu.trans (mul_le_of_le_one_right hc h1))
  have he : inner ℂ x y = inner ℂ u v + inner ℂ (x-u) y + inner ℂ u (y-v) := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_inner_le_norm _ _)).trans ?_)
  refine (add_le_add (add_le_add hk ((norm_inner_le_norm _ _).trans
    (mul_le_mul hu hy (norm_nonneg _) (mul_nonneg hc hε))))
    (mul_le_mul h hv (norm_nonneg _) (add_nonneg hn hc))).trans_eq ?_
  ring

theorem finite_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → Y) (y : κ → Y) (C : ι → κ → ℝ) (ε : ℝ)
    (h : ∀ i j, ‖inner ℂ (x i) (y j)‖ ≤ C i j * ε) :
    ‖inner ℂ (∑ i, x i) (∑ j, y j)‖ ≤ (∑ i, ∑ j, C i j) * ε := by
  rw [sum_inner,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [inner_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)

end BerryTabor.ChannelError
