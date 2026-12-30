module

public import BerryTabor.RareRapidScalar

@[expose] public section


/-!
# Polynomial losses for a cutoff homological inverse

The derivative of order n costs at most τ + (τ + 1)n powers of the
angular frequency. Uniformity at a resonant divisor follows from the
bounded derivatives of the normalized one-dimensional multiplier.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.Homological
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {freq : J → E → E}

def factor (freq : J → E → E) (δ : ℝ) (τ : ℕ) (k : L) (j : J) (x : E) :=
  ‖k‖^τ/δ * reciprocal (‖k‖^τ/δ * divisor freq j x (k:E))

theorem factor_smooth (hs : ∀ j, ContDiff ℝ ∞ (freq j))
    (δ : ℝ) (τ : ℕ) (k : L) (j : J) : ContDiff ℝ ∞ (factor freq δ τ k j) := by
  have hd : ContDiff ℝ ∞ (fun x => divisor freq j x k) :=
    (innerSL ℝ (k:E)).contDiff.comp (hs j)
  exact contDiff_const.mul (reciprocal_smooth.comp (contDiff_const.mul hd))

variable [Fintype J]

theorem uniform (hs : ∀ j, ContDiff ℝ ∞ (freq j))
    (hc : ∀ j, HasCompactSupport (freq j)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ j x, ‖iteratedFDeriv ℝ i (freq j) x‖ ≤ B := by
  choose C hC using fun (i : ℕ) j =>
    ((hc j).iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      ((hs j).continuous_iteratedFDeriv (by simp))
  obtain ⟨B,hB⟩ := Finite.exists_le fun ij : Fin (n+1) × J => C ij.1 ij.2
  exact ⟨max B 0,le_max_right _ _,fun i hi j x =>
    (hC i j x).trans ((hB (⟨i,by omega⟩,j)).trans (le_max_left _ _))⟩

theorem factor_bound (hs : ∀ j, ContDiff ℝ ∞ (freq j))
    (hc : ∀ j, HasCompactSupport (freq j)) (δ : ℝ) (τ n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : L) j x, ‖iteratedFDeriv ℝ n (factor freq δ τ k j) x‖ ≤
      C * (1+‖k‖)^(τ+(τ+1)*n) := by
  obtain ⟨B,hB,hb⟩ := uniform hs hc n
  obtain ⟨A,hA,ha⟩ := reciprocal_uniform n
  let b := |δ⁻¹|
  let c := 1 + b*B
  refine ⟨b * (↑n.factorial * A * c^n), by positivity, fun k j x => ?_⟩
  let w := 1+‖k‖
  let q := ‖k‖^τ/δ
  let T : E →L[ℝ] ℝ := q • innerSL ℝ (k:E)
  let S : ℝ →L[ℝ] ℝ := q • ContinuousLinearMap.id ℝ ℝ
  have hq : ‖q‖ ≤ b*w^τ := by
    unfold q b w
    rw [Real.norm_eq_abs, div_eq_mul_inv,abs_mul,abs_of_nonneg
      (pow_nonneg (norm_nonneg k) τ), mul_comm]
    gcongr
    linarith
  have hT : ‖T‖ ≤ b*w^(τ+1) := by
    have hi := ((innerSL ℝ (E:=E)).le_opNorm (k:E)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))
    unfold T
    rw [norm_smul,pow_succ,←mul_assoc]
    exact mul_le_mul hq (hi.trans (by change ‖k‖≤1+‖k‖; linarith)) (norm_nonneg _) (by positivity)
  have hS : ‖S‖ ≤ b*w^τ := by
    unfold S
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hq
  have hw : 1≤w := le_add_of_nonneg_right (norm_nonneg _)
  have hD : 1 ≤ c*w^(τ+1) := one_le_mul_of_one_le_of_one_le
    (by unfold c; exact le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hw)
  have hinner : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (T ∘ freq j) x‖ ≤ (c*w^(τ+1))^i := by
    intro i hi hin
    apply (T.norm_iteratedFDeriv_comp_left (hs j).contDiffAt (by simp : (i : ℕ∞ω) ≤ ∞)).trans
    refine (mul_le_mul hT (hb i hin j x) (norm_nonneg _) (by positivity)).trans ?_
    apply le_trans _ (le_self_pow₀ hD (by omega))
    unfold c
    nlinarith [pow_nonneg (by positivity : 0≤ w) (τ+1)]
  have ht := norm_iteratedFDeriv_comp_le reciprocal_smooth (T.contDiff.comp (hs j))
    (by simp : (n:ℕ∞ω) ≤ ∞) x (fun i hi => ha i hi _) hinner
  change ‖iteratedFDeriv ℝ n (S ∘ (reciprocal ∘ (T ∘ freq j))) x‖ ≤ _
  apply (S.norm_iteratedFDeriv_comp_left (reciprocal_smooth.comp
    (T.contDiff.comp (hs j))).contDiffAt (by simp : (n:ℕ∞ω) ≤ ∞)).trans
  refine (mul_le_mul hS ht (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,← pow_mul,pow_add]
  unfold w
  ring

end BerryTabor.Toroidal.Homological
