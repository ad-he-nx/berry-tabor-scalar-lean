module

public import BerryTabor.MatchingLocalFourierClassical

@[expose] public section


/-!
# The cutoff commutator for an unbounded angular matrix

The discrete difference bound for each angular mode is summable in
the mode index. Combining the individual multiplier commutators gives
the first-order estimate on the whole maximal weighted domain.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff _root_.Classical

local instance instMatrixCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instMatrixProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

theorem modulate_cut (f : SquareCut (Angle d)) (k : Label d) (v : Vec d) :
    modulate k (f.op volume v) = f.op volume (modulate k v) := by
  apply Lp.ext
  filter_upwards [modulate_apply k (f.op volume v),f.op_apply v,
    f.op_apply (modulate k v),modulate_apply k v] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

theorem modulate_sub (k : Label d) (u v : Vec d) :
    modulate k (u - v) = modulate k u - modulate k v := by
  apply Lp.ext
  filter_upwards [modulate_apply k (u-v),Lp.coeFn_sub u v,
    Lp.coeFn_sub (modulate k u) (modulate k v),modulate_apply k u,modulate_apply k v]
    with t h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,Pi.sub_apply,Pi.sub_apply,h₄,h₅,mul_sub]

namespace Principal

variable (A : Principal d)

def Difference :=
  ∃ (N : ℕ) (B : Label d → ℝ), Summable B ∧ (∀ k, 0 ≤ B k) ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k l n,
      ‖A.mode k (latticePoint h (n+l)) - A.mode k (latticePoint h n)‖ ≤
        h * B k * freq l ^ N * A.weight (latticePoint h n)

theorem commutator (ha : A.Difference)
    (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ {u w y : Vec d},
      Diagonal A.weight h u w → A.Matrix h u y →
      ∃ z, A.Matrix h (f.op volume u) z ∧ ‖z - f.op volume y‖ ≤ h*C*‖w‖ := by
  obtain ⟨N,B,hB,hb,hm⟩ := ha
  obtain ⟨L,hL,hc⟩ := commute_complex f hs N
  refine ⟨(∑' k, B k) * L,mul_nonneg (tsum_nonneg hb) hL,?_⟩
  intro h hh hh' u w y hw hy
  choose v hv hn using fun k => relative_diagonal
    (p := A.weight ∘ latticePoint h) (a := A.mode k ∘ latticePoint h)
    (fun n => A.pos _) (A.nonneg k) (fun n => A.control k _) hw
  have he : HasSum (fun k => modulate k (v k)) y := by
    have hu : Summable (fun k => modulate k (v k)) :=
      Summable.of_norm_bounded (A.summable.mul_right ‖w‖) (fun k => by
        rw [modulate_norm]; exact hn k)
    convert hu.hasSum using 1
    apply Matching.coeff_ext mFourierBasis
    intro n
    apply (hy n).unique
    have hh := coeff_sum hu.hasSum n
    simp only [modulate_coeff,hv,Function.comp_apply] at hh
    exact hh
  have hf (k n : Label d) :
      coeff (v k) n = A.mode k (latticePoint h n) * coeff u n := by
    exact hv k n
  choose z hz hz' using fun k =>
    hc (hb k) hh (fun n => A.pos (latticePoint h n)) (hm h hh hh' k) hw (hf k)
  let e (k) := modulate k (z k - f.op volume (v k))
  have hi (k) : ‖e k‖ ≤ B k * (h*L*‖w‖) := by
    unfold e
    rw [modulate_norm]
    exact (hz' k).trans_eq (by ring)
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hi (hB.mul_right _)
  let r := ∑' k, e k
  have hr : HasSum (fun k => modulate k (z k)) (r + f.op volume y) := by
    convert ht.of_norm.hasSum.add ((f.op volume).hasSum he) using 1
    funext k
    simp only [e,modulate_sub,modulate_cut,sub_add_cancel]
  refine ⟨r + f.op volume y,fun n => ?_,?_⟩
  · have hh := coeff_sum hr n
    simp only [modulate_coeff,hz] at hh
    exact hh
  rw [add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hi (hB.mul_right _)).trans_eq ?_)
  rw [tsum_mul_right]
  ring

end Principal
end BerryTabor.Toroidal.FourierLocal
