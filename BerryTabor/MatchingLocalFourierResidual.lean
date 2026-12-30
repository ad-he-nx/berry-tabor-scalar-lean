module

public import BerryTabor.MatchingLocalFourierCoercive
public import BerryTabor.MatchingLocalFourierFreeze

@[expose] public section


/-!
# From a fixed principal matrix to arbitrarily accurate frozen coordinates

A single configuration chart is used throughout. The number of angular
windows may depend on the target accuracy. Their commutator constants
only affect how small the semiclassical parameter has to be.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

variable {d : ℕ} {K : Type} [Fintype K]

theorem pack_difference (B : Windows d K) (z z₀ : K → Vec d) (y v : Vec d) :
    ‖pack (fun j => z j - cut B j v)‖ ≤
      ‖pack (fun j => z j - cut B j (z₀ j))‖ +
      ‖pack (fun j => cut B j (z₀ j-y))‖ + ‖y-v‖ := by
  let a := pack (fun j => z j - cut B j (z₀ j))
  let b := pack (fun j => cut B j (z₀ j - y))
  let c := pack (fun j => cut B j (y-v))
  have he : pack (fun j => z j - cut B j v) = a + b + c := by
    ext1 j
    change z j - cut B j v =
      (z j - cut B j (z₀ j)) + cut B j (z₀ j-y) + cut B j (y-v)
    rw [map_sub,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (cut_norm B _).le)

theorem eventually_small {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h*C ≤ r := by
  have hc : Tendsto (fun h : ℝ => h*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Ioi 0))).mul_const C
  exact (hc.eventually (gt_mem_nhds hr)).mono fun _ h => le_of_lt h

namespace Principal

variable (A : Principal d)

/-- An unbounded chart equation at one h. The norm on the right permits
a lower-order error measured relative to the weight. -/
def Equation (h : ℝ) (u v : Vec d) (C g : ℝ) :=
  ∃ w y, Diagonal A.weight h u w ∧ A.Matrix h u y ∧
    ‖y - v‖ ≤ h*C * (‖w‖ + g)

def Residual (B : Windows d K) (h : ℝ) (u v : Vec d) (ε : ℝ) :=
  ∃ z : K → Vec d, (∀ j, Diagonal (A.val (B.center j)) h (cut B j u) (z j)) ∧
    ‖pack (fun j => z j - cut B j v)‖ ≤ ε

theorem prepare {C₀ η r R : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {I : Type} [Fintype I] (B : Windows d I) {b : Label d → ℝ},
      (∀ k, 0 ≤ b k) → B.Oscillation b → Summable (fun k => b k * A.major k) →
      (∑' k, b k * A.major k) ≤ ρ →
      (∀ j t, (B.cut j).val t ≠ 0 → ∀ ξ, |A.val (B.center j) ξ| ≤ R →
        |A.val t ξ - A.val (B.center j) ξ| ≤ r) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {u v : Vec d} {g : ℝ}, ‖u‖ + ‖v‖ ≤ g →
        A.Equation h u v C₀ g → A.Residual B h u v (η*g) := by
  obtain ⟨C,c,hC,hc,he⟩ := A.elliptic
  obtain ⟨ρ,hρ,ha⟩ := absorption hC (show 0 ≤ 1+c by positivity) hη
  let T := C * (|R| + c + 1)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨min ρ (r/T),by positivity,?_⟩
  intro I _ B b hb ho hs hsum
  constructor
  · intro j t hj ξ hξ
    have hu : A.weight ξ ≤ T := (he (B.center j) ξ).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (A.val (B.center j) ξ),le_abs_self R]) hC.le)
    refine (A.variation hs (ho j t hj) ξ).trans ?_
    exact (mul_le_mul (hsum.trans (min_le_right _ _)) hu (A.pos ξ).le
      (div_pos hr ht).le).trans_eq (div_mul_cancel₀ _ ht.ne')
  obtain ⟨L,_,hL⟩ := A.cut_diagonal B (fun j => A.val (B.center j)) (fun _ => A.shift _)
  obtain ⟨M,_,hM⟩ := A.cut_diagonal B (fun _ => A.weight) (fun _ => A.weight_shift)
  filter_upwards [self_mem_nhdsWithin,eventually_small zero_lt_one 1,
    eventually_small (by norm_num : (0:ℝ) < 1/2) M,eventually_small hρ (L+C₀),
    eventually_small hρ C₀] with h (hh : 0 < h) hh' hm hl hl'
  rw [mul_one] at hh'
  rintro u v g huv ⟨w,y,hw,hy,herr⟩
  obtain ⟨z₀,hz₀,hz₀'⟩ := A.freeze B hb ho hs (hsum.trans (min_le_left _ _)) hw hy
  obtain ⟨z,hz,hz'⟩ := hL hh hh' hw hz₀
  obtain ⟨z',ht',ht''⟩ := hM hh hh' hw (fun _ => hw)
  have hg := (add_nonneg (norm_nonneg u) (norm_nonneg v)).trans huv
  refine ⟨z,hz,ha (norm_nonneg w) hg ?_ ?_⟩
  · refine (pack_difference B z z₀ y v).trans ((add_le_add (add_le_add hz' hz₀') herr).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hl (norm_nonneg w),
      mul_le_mul_of_nonneg_right hl' hg]
  have hwindows := weighted_windows A B (v := v) hC hc he hz ht'
    (ht''.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  refine hwindows.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le))
  linarith only [huv,mul_le_mul_of_nonneg_left huv hc,norm_nonneg u,
    mul_nonneg hc (norm_nonneg v)]

end Principal
end BerryTabor.Toroidal.FourierLocal
