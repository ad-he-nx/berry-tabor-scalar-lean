module

public import BerryTabor.SameOrderEstimate

@[expose] public section


/-! # The correction is small relative to the regularized graph norm -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}
namespace SameOrder

variable {A : Principal d} {a : ℝ → Label d → Point d → ℂ} {m : ℕ}


theorem close (ho : SameOrder A a m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u w v : Vec d},
      Diagonal A.weight h u w → ModeEntries (a h) h u v →
        ∃ y, A.Matrix h u y ∧ ‖y - v‖ ≤ h*B * ‖w‖ := by
  obtain ⟨b,hb,hs,he⟩ := ho.residual
  refine ⟨∑' k, b k,tsum_nonneg hb,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh (hp : 0 < h)
  intro u w v hw hv
  choose D hD hd using fun k => relative_diagonal
    (p := A.weight ∘ latticePoint h) (a := fun n => A.mode k (latticePoint h n) -
      a h k (latticePoint h n)) (fun _ => A.pos _) (mul_nonneg hp.le (hb k)) (hh k) hw
  have hn (k) : ‖modulate k (D k)‖ ≤ h * b k * ‖w‖ :=
    (modulate_norm _ _).trans_le (hd k)
  have hc := (hs.mul_left h).mul_right ‖w‖
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hc
  refine ⟨(∑' k, modulate k (D k)) + v,fun n => ?_,?_⟩
  · have hh' := (coeff_sum ht.of_norm.hasSum n).add (hv n)
    rw [coeff,inner_add_right]
    convert hh' using 1
    funext k
    simp only [modulate_coeff,hD,sub_mul,sub_add_cancel]
    rfl
  rw [add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hn hc).trans_eq ?_)
  rw [tsum_mul_right,tsum_mul_left]

theorem graph (ho : SameOrder A a m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u w v : Vec d},
      Diagonal A.weight h u w → ModeEntries (a h) h u v → ‖w‖ ≤ B*(‖u‖+‖v‖) := by
  obtain ⟨B,hB,hb⟩ := A.graph_estimate
  obtain ⟨C,hC,hc⟩ := ho.close
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hb,hc,eventually_small (by norm_num : (0:ℝ) < 1/2) (B*C)]
    with h he hu hh
  intro u w v hw hv
  obtain ⟨y,hy,hz⟩ := hu hw hv
  have ha := mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add y v).trans
    (add_le_add_left hz _)) hB
  linarith only [he hw hy,ha,mul_le_mul_of_nonneg_right hh (norm_nonneg w)]

end SameOrder
end BerryTabor.Toroidal.FourierLocal
