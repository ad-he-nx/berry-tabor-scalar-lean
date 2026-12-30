module

public import BerryTabor.MatchingLocalFourierSeries

@[expose] public section


/-!
# Commutators of frozen multipliers with smooth angular tests

A polynomial shift estimate for the multiplier gives an O(h) bound
from its weighted Fourier domain. The argument expands only the fixed
test function. It applies to vectors in the maximal multiplier domain.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open Matching (TorusSpace)
open scoped ContDiff Classical

local instance instCommuteCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instCommuteProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

theorem diagonal {a : Label d → ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ k, ‖a k‖ ≤ M)
    (u : Vec d) : ∃ v : Vec d, (∀ k, coeff v k = a k * coeff u k) ∧ ‖v‖ ≤ M * ‖u‖ := by
  let b := mFourierBasis (d := Fin d)
  let A := Weighted.op (Equiv.refl _) hM ha
  refine ⟨b.repr.symm (A (b.repr u)),fun k => ?_,?_⟩
  · change inner ℂ (b k) _ = a k * inner ℂ (b k) _
    rw [← b.repr_apply_apply,← b.repr_apply_apply,b.repr.apply_symm_apply]
    rfl
  rw [LinearIsometryEquiv.norm_map]
  exact ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (A.opNorm_le_bound hM (Weighted.act_bound _ hM ha)) (norm_nonneg _))).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])

theorem relative_diagonal {p : Label d → ℝ} {a : Label d → ℂ} {M : ℝ}
    (hp : ∀ n, 0 < p n) (hM : 0 ≤ M) (ha : ∀ n, ‖a n‖ ≤ M * p n)
    {u w : Vec d} (hw : ∀ n, coeff w n = (p n:ℂ) * coeff u n) :
    ∃ v : Vec d, (∀ n, coeff v n = a n * coeff u n) ∧ ‖v‖ ≤ M * ‖w‖ := by
  have hb (n) : ‖a n / (p n:ℂ)‖ ≤ M := by
    rw [norm_div,Complex.norm_of_nonneg (hp n).le,div_le_iff₀ (hp n)]
    exact ha n
  obtain ⟨v,hv,hn⟩ := diagonal hM hb w
  refine ⟨v,fun n => ?_,hn⟩
  rw [hv,hw,← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp n).ne')]

theorem coeff_sum {ι : Type} {v : ι → Vec d} {u : Vec d}
    (h : HasSum v u) (n : Label d) : HasSum (fun i => coeff (v i) n) (coeff u n) :=
  (innerSL ℂ (mFourierBasis n)).hasSum h

theorem commute_complex (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project))
    (N : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {C : ℝ}, 0 ≤ C →
      ∀ {p : Label d → ℝ} {q : Label d → ℂ} {h : ℝ}, 0 < h → (∀ n, 0 < p n) →
      (∀ k n, ‖q (n+k) - q n‖ ≤ h * C * freq k ^ N * p n) →
      ∀ {u w v : Vec d}, (∀ n, coeff w n = (p n:ℂ) * coeff u n) →
      (∀ n, coeff v n = q n * coeff u n) →
      ∃ z : Vec d, (∀ n, coeff z n = q n * coeff (f.op volume u) n) ∧
        ‖z - f.op volume v‖ ≤ h * C * L * ‖w‖ := by
  let a := mFourierCoeff (asComplex f hs)
  let b (k) := ‖a k‖ * freq k ^ N
  have hb : Summable b := weighted_series (g := asComplex f hs)
    (Complex.ofRealCLM.contDiff.comp hs) N
  have hn (k) : 0 ≤ b k := mul_nonneg (norm_nonneg _) (pow_nonneg
    (zero_le_one.trans (freq_ge _)) _)
  refine ⟨∑' k, b k,tsum_nonneg hn,?_⟩
  intro C hc p q h hh hp hq u w v hw hv
  have he (k) := relative_diagonal (a := fun n => q (n+k) - q n) hp
    (show 0 ≤ h * C * freq k ^ N from mul_nonneg (mul_nonneg hh.le hc)
      (pow_nonneg (zero_le_one.trans (freq_ge k)) _))
    (hq k) hw
  choose D hD hD' using he
  let y (k) := a k • modulate k (D k)
  have hy (k) : ‖y k‖ ≤ b k * (h*C*‖w‖) := by
    unfold y
    rw [norm_smul,modulate_norm]
    exact (mul_le_mul_of_nonneg_left (hD' k) (norm_nonneg _)).trans_eq (by unfold b; ring)
  have hsum : Summable (fun k => ‖y k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    hy (hb.mul_right _)
  refine ⟨(∑' k, y k) + f.op volume v,fun n => ?_,?_⟩
  · have hl := (coeff_sum hsum.of_norm.hasSum n).add (coeff_sum (cut_series f hs v) n)
    have hr := (coeff_sum (cut_series f hs u) n).mul_left (q n)
    rw [coeff,inner_add_right]
    apply hl.unique
    convert hr using 1
    funext k
    change coeff (a k • modulate k (D k)) n + coeff (a k • modulate k v) n =
      q n * coeff (a k • modulate k u) n
    have hu (v : Vec d) : coeff (a k • modulate k v) n = a k * coeff v (n-k) := by
      exact (inner_smul_right _ _ _).trans (congrArg (a k * ·) (modulate_coeff v n k))
    rw [hu,hu,hu,hD,hv,sub_add_cancel]
    ring
  rw [add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hy (hb.mul_right _)).trans_eq ?_)
  rw [tsum_mul_right]
  ring

theorem commute (f : SquareCut (Angle d)) (hs : ContDiff ℝ ∞ (f.val ∘ project))
    (N : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {p q : Label d → ℝ} {h : ℝ}, 0 < h → (∀ n, 0 < p n) →
      (∀ k n, |q (n+k) - q n| ≤ h * C * freq k ^ N * p n) →
      ∀ {u w v : Vec d}, (∀ n, coeff w n = (p n:ℂ) * coeff u n) →
      (∀ n, coeff v n = (q n:ℂ) * coeff u n) →
      ∃ z : Vec d, (∀ n, coeff z n = (q n:ℂ) * coeff (f.op volume u) n) ∧
        ‖z - f.op volume v‖ ≤ h * L * ‖w‖ := by
  obtain ⟨L,hL,hc'⟩ := commute_complex f hs N
  refine ⟨C * L,mul_nonneg hc hL,?_⟩
  intro p q h hh hp hq u w v hw hv
  obtain ⟨z,hz,he⟩ := hc' hc (q := fun n => (q n:ℂ)) hh hp (fun k n => by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hq k n) hw hv
  exact ⟨z,hz,he.trans_eq (by ring)⟩

end BerryTabor.Toroidal.FourierLocal
