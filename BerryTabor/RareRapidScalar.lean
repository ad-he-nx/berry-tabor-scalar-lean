module

public import BerryTabor.RareWaveProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section


/-!
# Derivative bounds on the scalar homological multiplier

The normalized cutoff divided by its argument is smooth on the entire
real line. Outside a fixed compact interval it is exactly the reciprocal.
Each derivative is bounded, including at a zero frequency.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.Homological
open Symbol

def reciprocal (t : ℝ) : ℝ := cut t / t

lemma reciprocal_smooth : ContDiff ℝ ∞ reciprocal := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with y hy
    rw [reciprocal,cut_zero (abs_le.mpr ⟨hy.1.le,hy.2.le⟩),zero_div]
  · have hc : ContDiff ℝ ∞ cut := contDiff_const.sub bump.contDiff
    exact hc.contDiffAt.div contDiffAt_id ht

lemma reciprocal_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖iteratedFDeriv ℝ n reciprocal t‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (reciprocal_smooth.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  refine ⟨max B (n.factorial:ℝ),le_max_of_le_right (by positivity),fun t => ?_⟩
  by_cases ht : |t| ≤ 2
  · exact (hB t (abs_le.mp ht)).trans (le_max_left _ _)
  have he : reciprocal =ᶠ[𝓝 t] Inv.inv := by
    filter_upwards [(continuous_abs.tendsto t).eventually
      (lt_mem_nhds (lt_of_not_ge ht))] with x hx
    rw [reciprocal,cut_one (le_of_lt hx),one_div]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,he.iteratedDeriv_eq n,
    iteratedDeriv_eq_iterate,iter_deriv_inv,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,abs_zpow,
    show (-1:ℤ) - n = -((n+1 : ℕ) : ℤ) by omega,zpow_neg,zpow_natCast]
  have hl : 1 ≤ |t| := by linarith
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hl))).trans (le_max_right _ _)

lemma reciprocal_uniform (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ t, ‖iteratedFDeriv ℝ i reciprocal t‖ ≤ B := by
  choose C hC hc using reciprocal_bound
  obtain ⟨B,hB⟩ := Finite.exists_le fun i : Fin (n+1) => C i.val
  refine ⟨B,(hC 0).trans (hB ⟨0,by omega⟩),fun i hi t => ?_⟩
  exact (hc i t).trans (hB ⟨i,by omega⟩)

/-- The normalized divisor identity is valid also when the multiplier
scale or the unnormalized divisor vanishes. -/
lemma solve (q : ℂ) (δ r ξ : ℝ) (τ : ℕ) :
    Complex.I * Matching.generator q ξ (scaled δ τ r ξ) =
      (r^τ/δ * reciprocal (r^τ/δ * ξ)) • q := by
  let c := r^τ/δ
  have he : ξ*r^τ/δ = c*ξ := by unfold c; ring
  change _ = (c * reciprocal (c * ξ)) • q
  rw [Matching.generator,scaled,he,reciprocal]
  by_cases hc : c = 0
  · rw [hc,zero_mul,cut_zero (by simp),zero_mul]
    simp
  by_cases hξ : ξ = 0
  · simp [hξ]
  rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div (cut _) _,Complex.ofReal_mul]
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hξ' : (ξ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  field_simp [Complex.I_ne_zero]

end BerryTabor.Toroidal.Homological
