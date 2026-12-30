module

public import BerryTabor.MatchingLocalFourierResidual

@[expose] public section


/-!
# Elliptic graph bounds for unbounded left principal operators

Only the maximal weighted Fourier domain is used at this stage.
A single sufficiently fine angular partition works for every small h.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}

namespace Principal

theorem graph_estimate (A : Principal d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u w y : Vec d},
      Diagonal A.weight h u w → A.Matrix h u y → ‖w‖ ≤ B*(‖u‖+‖y‖) := by
  obtain ⟨C,c,hC,hc,he⟩ := A.elliptic
  let δ := 1/(8*C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨I,_,B,b,hb,ho,hs⟩ := Windows.exists_control (J := Unit)
    (G := fun _ => A.major) (fun _ => A.summable) (fun _ => A.nonneg) hδ
  obtain ⟨L,_,hL⟩ := A.cut_diagonal B (fun j => A.val (B.center j)) (fun _ => A.shift _)
  obtain ⟨M,_,hM⟩ := A.cut_diagonal B (fun _ => A.weight) (fun _ => A.weight_shift)
  refine ⟨4*C*(1+c),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_small zero_lt_one 1,
    eventually_small (by norm_num : (0:ℝ) < 1/2) M,eventually_small hδ L] with
    h (hh : 0 < h) hh' hm hl
  rw [mul_one] at hh'
  intro u w y hw hy
  obtain ⟨z₀,hz₀,hz₀'⟩ := A.freeze B hb ho (hs ()).1 (hs ()).2 hw hy
  obtain ⟨z,hz,hz'⟩ := hL hh hh' hw hz₀
  obtain ⟨z',ht',ht''⟩ := hM hh hh' hw (fun _ => hw)
  have hu := weighted_windows A B (v := y) hC hc he hz ht'
    (ht''.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  have ht := (pack_difference B z z₀ y y).trans
    (add_le_add (add_le_add (hz'.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
      hz₀') le_rfl)
  rw [sub_self,norm_zero,add_zero] at ht
  have heq : C * δ = 1/8 := by unfold δ; field_simp
  linarith only [hu,mul_le_mul_of_nonneg_left ht hC.le,
    congrArg (· * ‖w‖) heq,mul_nonneg hC.le (norm_nonneg u),
    mul_nonneg (mul_nonneg hC.le hc) (norm_nonneg y)]

end Principal
end BerryTabor.Toroidal.FourierLocal
