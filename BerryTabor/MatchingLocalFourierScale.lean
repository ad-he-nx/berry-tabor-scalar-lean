module

public import BerryTabor.MatchingLocalFourierGradient

@[expose] public section


/-!
# Negative-order multipliers and a bounded regularization

The factor with parameter t will be removed by a limit as t tends to
zero. All difference estimates gain one order uniformly in that parameter.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}

def damp (t : ℝ) (x : Point d) := (1 + t * ‖x‖)⁻¹

def decay (j : ℕ) (x : Point d) := damp 1 x ^ j

def scale (j m : ℕ) (t : ℝ) (x : Point d) := damp t x ^ m * decay j x

def level (p : Point d → ℝ) (j : ℕ) (x : Point d) := p x * decay j x

variable {x y : Point d} {t h R : ℝ}

theorem damp_pos (ht : 0 ≤ t) (x : Point d) : 0 < damp t x := by unfold damp; positivity

theorem damp_le (ht : 0 ≤ t) (x : Point d) : damp t x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _)))

theorem decay_pos (j : ℕ) (x : Point d) : 0 < decay j x :=
  pow_pos (damp_pos zero_le_one _) _

theorem decay_le (j : ℕ) (x : Point d) : decay j x ≤ 1 :=
  pow_le_one₀ (damp_pos zero_le_one _).le (damp_le zero_le_one _)

theorem scale_pos (j m : ℕ) (ht : 0 ≤ t) (x : Point d) : 0 < scale j m t x :=
  mul_pos (pow_pos (damp_pos ht _) _) (decay_pos _ _)

theorem scale_le (j m : ℕ) (ht : 0 ≤ t) (x : Point d) : scale j m t x ≤ decay j x :=
  mul_le_of_le_one_left (decay_pos _ _).le (pow_le_one₀ (damp_pos ht _).le (damp_le ht _))

theorem scale_limit (j m : ℕ) (x : Point d) :
    Tendsto (fun t => scale j m t x) (𝓝[>] 0) (𝓝 (decay j x)) := by
  have hc : ContinuousAt (fun t => scale j m t x) 0 := by
    unfold scale damp
    fun_prop (disch := norm_num)
  simpa only [ContinuousWithinAt,scale,damp,zero_mul,add_zero,inv_one,one_pow,one_mul] using
    hc.continuousWithinAt (s := Ioi 0)

theorem damp_shift (_hh : 0 < h) (hh' : h ≤ 1) (hR : 0 ≤ R) (he : ‖y-x‖ ≤ h*R) :
    damp 1 y ≤ (1+R) * damp 1 x := by
  simp only [damp,one_mul]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,
    div_le_iff₀ (by positivity)]
  have hu := (norm_sub_norm_le x y).trans ((norm_sub_rev _ _).trans_le
    (he.trans (mul_le_of_le_one_left hR hh')))
  linarith [mul_nonneg hR (norm_nonneg y)]

theorem decay_shift (j : ℕ) (hh : 0 < h) (hh' : h ≤ 1) (hR : 0 ≤ R) (he : ‖y-x‖ ≤ h*R) :
    decay j y ≤ (1+R)^j * decay j x := by
  unfold decay
  rw [← mul_pow]
  exact pow_le_pow_left₀ (damp_pos zero_le_one _).le (damp_shift hh hh' hR he) j

theorem damp_diff (ht : 0 ≤ t) (ht' : t ≤ 1) (he : ‖y-x‖ ≤ h*R) :
    |damp t y - damp t x| ≤ h * R * damp t y * damp 1 x := by
  have h₁ : |damp t y - damp t x| =
      |‖x‖ - ‖y‖| * damp t y * (t * damp t x) := by
    have hu : damp t y - damp t x = (‖x‖ - ‖y‖) * damp t y * (t * damp t x) := by
      unfold damp
      field_simp
      ring
    rw [hu,abs_mul,abs_mul,abs_of_pos (damp_pos ht _),
      abs_of_nonneg (mul_nonneg ht (damp_pos ht _).le)]
  have h₂ : t * damp t x ≤ damp 1 x := by
    simp only [damp,one_mul,← div_eq_mul_inv,← one_div (1 + ‖x‖)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [h₁]
  have he' : |‖x‖ - ‖y‖| ≤ h * R := by rw [abs_sub_comm]; exact (abs_norm_sub_norm_le _ _).trans he
  exact mul_le_mul (mul_le_mul_of_nonneg_right he' (damp_pos ht y).le)
    h₂ (mul_nonneg ht (damp_pos ht _).le)
      (mul_nonneg ((norm_nonneg _).trans he) (damp_pos ht _).le)

theorem scale_diff (j m : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) (hR : 0 ≤ R) (he : ‖y-x‖ ≤ h*R) :
    |scale j m t y - scale j m t x| ≤
      h * ((j:ℝ) + m) * (1+R)^(j+1) * decay (j+1) x := by
  have hd := damp_pos zero_le_one x
  have hu := damp_pos ht y
  have hv := damp_pos ht x
  induction j with
  | zero =>
    simp only [scale,decay,pow_zero,mul_one,Nat.cast_zero,zero_add,pow_one]
    induction m with
    | zero => simp
    | succ m ih =>
      have hz := damp_diff ht ht' he
      have hw : |damp t y ^ (m+1) - damp t x ^ (m+1)| ≤
          |damp t y ^ m - damp t x ^ m| * damp t y +
          |damp t y - damp t x| * damp t x ^ m := by
        convert abs_add_le ((damp t y ^ m - damp t x ^ m) * damp t y)
          ((damp t y - damp t x) * damp t x ^ m) using 1
        · congr 1; ring
        rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos (pow_pos hv _)]
      refine hw.trans ((add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (damp_le ht y))
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hv.le (damp_le ht x)))).trans ?_)
      refine (add_le_add ih (hz.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (damp_le ht _)) hd.le))).trans ?_
      push_cast
      linarith only [mul_nonneg hh.le hd.le]
  | succ j ih =>
    have hz := damp_diff zero_le_one le_rfl he
    have hq := damp_shift hh hh' hR he
    have hw : |scale (j+1) m t y - scale (j+1) m t x| ≤
        |scale j m t y - scale j m t x| * damp 1 y +
        |damp 1 y - damp 1 x| * scale j m t x := by
      convert abs_add_le ((scale j m t y - scale j m t x) * damp 1 y)
        ((damp 1 y - damp 1 x) * scale j m t x) using 1
      · congr 1; unfold scale decay; ring
      rw [abs_mul,abs_mul,abs_of_pos (damp_pos zero_le_one _),abs_of_pos (scale_pos j m ht x)]
    have he' : R ≤ (1+R)^(j+1) := (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right hR) (by omega))
    refine hw.trans ((add_le_add
      (mul_le_mul ih hq (damp_pos zero_le_one _).le
        (by have := decay_pos (j+1) x; positivity))
      (mul_le_mul (hz.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left he' hh.le) hq
          (damp_pos zero_le_one _).le (by positivity)) hd.le))
        (scale_le j m ht x) (scale_pos j m ht x).le (by positivity))).trans_eq ?_)
    unfold decay
    push_cast
    ring

end BerryTabor.Toroidal.FourierLocal
