module

public import BerryTabor.ConcentrationGrowth
public import BerryTabor.MatchingWaveGrowingBase

@[expose] public section


/-!
# Relative Taylor remainder

The denominator in a matrix column is evaluated at the input action.
The numerator is evaluated at the Weyl midpoint. A polynomial bound
on the ratio is absorbed by rapid angular decay.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower.Weight

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open scoped ContDiff

variable {d k : ℕ} {H : Batch.FunctionSpace d} (W : Weight H) (A : SmoothLower d k)
    (hb : A.RelativeBounds W)

def ratio (h : ℝ) (x : Space d) (q : lattice d) :=
  W.f x / W.f (x-(h/2) • (q:Space d))

theorem ratio_nonneg (h : ℝ) (x : Space d) (q : lattice d) :
    0 ≤ W.ratio h x q := div_nonneg (W.positive x).le (W.positive _).le

theorem ratio_bound : ∃ K : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, |h| ≤ 1 →
    ∀ x q, W.ratio h x q ≤ D*(1+‖q‖)^K := by
  obtain ⟨K,D,hD,hd⟩ := W.growth
  refine ⟨K,D,hD,fun h hh x q => ?_⟩
  let z := (h/2) • (q:Space d)
  have he : ‖coord d z‖ ≤ ‖q‖ := by
    refine (RapidModes.coord_small z).trans ?_
    rw [show z = (h/2) • (q:Space d) from rfl,norm_smul,Real.norm_eq_abs,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  rw [ratio,div_le_iff₀ (W.positive _)]
  have hu := hd (coord d (x-z)) (coord d z)
  rw [← map_add,sub_add_cancel] at hu
  refine hu.trans ?_
  have hp := W.positive (x-z)
  change D * (1+‖coord d z‖)^K * W.f (x-z) ≤ D * (1+‖q‖)^K * W.f (x-z)
  gcongr

include hb in
theorem dominated (i : ℕ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ q, 0 ≤ B q) ∧ ∀ h : ℝ, |h| ≤ 1 →
    ∀ x q t, |t| ≤ 1 → W.ratio h x q * ‖(W.normalized A).value H i t x q‖ ≤ B q := by
  obtain ⟨K,D,hD,hd⟩ := W.ratio_bound
  let p := Module.finrank ℤ (lattice d) + 1
  obtain ⟨C,hC,hc⟩ := (W.normalized A).uniform_decay H (W.bounds A hb) i (K+p) 1
  refine ⟨fun q => D*C * ((1+‖q‖)^p)⁻¹,
    (RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _)).mul_left _,
    fun q => by positivity,fun h hh x q t ht => ?_⟩
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  let v := ‖(W.normalized A).value H i t x q‖
  calc W.ratio h x q * v * (1+‖q‖)^p ≤ D*(1+‖q‖)^K * v * (1+‖q‖)^p := by
          have hv : 0 ≤ v := norm_nonneg _
          gcongr
          exact hd h hh x q
       _ = D * (v * (1+‖q‖)^(K+p)) := by rw [pow_add]; ring
       _ ≤ D*C := mul_le_mul_of_nonneg_left (hc t ht x q) hD

def relative (h : ℝ) : Modes Unit (Space d) (lattice d) :=
  fun _ x q => (W.f (x-(h/2) • (q:Space d)))⁻¹ • A.value H 0 h x q

theorem relative_eq (h : ℝ) (x : Space d) (q : lattice d) :
    W.relative A h () x q = W.ratio h x q • (W.normalized A).value H 0 h x q := by
  rw [relative,W.normalized_value,smul_smul,ratio,div_eq_mul_inv (W.f x),
    mul_right_comm,mul_inv_cancel₀ (W.positive x).ne',one_mul]

include hb in
theorem controlled {h : ℝ} (hh : |h| ≤ 1) : Controlled (W.relative A h) := by
  obtain ⟨B,hB,hB',ha⟩ := W.dominated A hb 0
  refine ⟨B,hB,hB',fun q j x => ?_⟩
  cases j
  rw [W.relative_eq,norm_smul,Real.norm_of_nonneg (W.ratio_nonneg _ _ _)]
  exact ha h hh x q h hh

theorem poly_eq (i : ℕ) (h : ℝ) (x : Space d) (q : lattice d) :
    (W.growing A hb).relative i h () x q =
      W.ratio h x q • ((W.normalized A).lower H (W.bounds A hb)).a i () x q := by
  rw [W.normalized_poly A hb,smul_smul,ratio,div_eq_mul_inv (W.f x),mul_right_comm,
    mul_inv_cancel₀ (W.positive x).ne',one_mul]
  rfl

theorem pointwise (n : ℕ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ q, 0 ≤ B q) ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x q,
        ‖W.relative A h () x q - ∑ i ∈ Finset.range (n+1),
          h^i • (W.growing A hb).relative (i+1) h () x q‖ ≤ B q * h^(n+1) := by
  obtain ⟨C,hC,hC',hc⟩ := W.dominated A hb (n+1)
  refine ⟨fun q => C q / (n.factorial:ℝ),hC.div_const _,
    fun q => div_nonneg (hC' q) (by positivity),fun h hh hm x q => ?_⟩
  let P := W.normalized A
  have hp := W.bounds A hb
  have hs : ContDiff ℝ ((n : ℕ∞ω) + 1) (fun s => P.value H 0 s x q) :=
    (P.smooth_value H 0 x q).of_le (by simp)
  have hr : 0 < W.ratio h x q := div_pos (W.positive x) (W.positive _)
  have he (t : ℝ) (ht : t ∈ Icc 0 h) :
      ‖iteratedDerivWithin (n+1) (fun s => P.value H 0 s x q) (Icc 0 h) t‖ ≤
        C q / W.ratio h x q := by
    rw [P.within H hp _ hh ht,le_div_iff₀ hr,mul_comm]
    exact hc h ((abs_of_pos hh).trans_le hm) x q t ((abs_of_nonneg ht.1).trans_le (ht.2.trans hm))
  have ht := taylor_mean_remainder_bound hs.contDiffOn (right_mem_Icc.mpr hh.le) he
  rw [sub_zero,P.within_poly H hp n hh] at ht
  simp only [W.relative_eq,W.poly_eq A hb,smul_comm (h^_) (W.ratio h x q),← Finset.smul_sum,
    ← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  refine (mul_le_mul_of_nonneg_left ht hr.le).trans_eq ?_
  field_simp

end BerryTabor.Toroidal.Angular.SmoothLower.Weight
