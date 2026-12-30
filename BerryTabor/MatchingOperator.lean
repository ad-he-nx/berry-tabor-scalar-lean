module

public import BerryTabor.Matching
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# Unbounded self-adjoint operators and the scale of matching

In the spectral matching argument one may start directly from a self-adjoint
partially defined operator and a complete eigenbasis. The Gram hypothesis is
an operator-norm bound on the Euclidean coefficient space. For applications
we fix the tolerance at 3/4, which gives a lower synthesis bound of 1/2.
The last lemma checks the specific powers at order K = 3d + 3.
-/

noncomputable section

namespace BerryTabor.Matching

open Filter WithLp
open scoped Topology

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Classical in
/-- The Gram matrix acting on the Euclidean coefficient space. -/
def gramOperator [Fintype ι] (v : ι → E) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.gram ℂ v).toEuclideanLin.toContinuousLinearMap

theorem gram_quadratic [Fintype ι] (v : ι → E) (c : ι → ℂ) :
    inner ℂ (toLp 2 c) (gramOperator v (toLp 2 c)) =
      inner ℂ (∑ i, c i • v i) (∑ i, c i • v i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact Matrix.star_dotProduct_gram_mulVec v c c

/-- A quantitative lower synthesis bound from closeness of Gram to identity. -/
theorem frame_of_gram [Fintype ι] (v : ι → E) {lower : ℝ} (hl : 0 ≤ lower)
    (hg : ‖ContinuousLinearMap.id ℂ _ - gramOperator v‖ ≤ 1 - lower ^ 2)
    (c : ι → ℂ) :
    lower * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ ‖∑ i, c i • v i‖ := by
  let x : EuclideanSpace ℂ ι := toLp 2 c
  let y := ∑ i, c i • v i
  let D := ContinuousLinearMap.id ℂ _ - gramOperator v
  have hb : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ (1 - lower ^ 2) * ‖x‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 - ‖y‖ ^ 2 = RCLike.re (inner ℂ x (D x)) := by
        change ‖x‖ ^ 2 - ‖y‖ ^ 2 = RCLike.re (inner ℂ x (x - gramOperator v x))
        rw [inner_sub_right, map_sub, gram_quadratic v c,
          norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      _ ≤ ‖inner ℂ x (D x)‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖D x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * ((1 - lower ^ 2) * ‖x‖) := mul_le_mul_of_nonneg_left
        ((D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))) (norm_nonneg _)
      _ = (1 - lower ^ 2) * ‖x‖ ^ 2 := by ring
  have hlb : lower * ‖x‖ ≤ ‖y‖ := by
    apply (sq_le_sq₀ (mul_nonneg hl (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow]
    linarith
  rw [EuclideanSpace.norm_eq] at hlb
  exact hlb

/-- Derive the weak eigenvector identity for any vector in the domain of a
possibly unbounded self-adjoint operator. -/
theorem weak_eigenvector [CompleteSpace E] (P : E →ₗ.[ℂ] E)
    (hP : IsSelfAdjoint P) (x v : P.domain) {μ : ℝ}
    (hx : P x = (μ : ℂ) • (x : E)) :
    inner ℂ (x : E) (P v) = (μ : ℂ) * inner ℂ (x : E) (v : E) := by
  have hsym : P.IsFormalAdjoint P := by
    have h := LinearPMap.adjoint_isFormalAdjoint hP.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hP] at h
  have h := hsym x v
  rw [hx, inner_smul_left, Complex.conj_ofReal] at h
  exact h.symm

/-- The geometric input at one positive value of h. The label type ι refers
to the retained sites, and κ indexes the full eigenbasis with multiplicity. -/
structure Quasimodes [Fintype ι] (model : ι → ℝ) (actual : κ → ℝ)
    (radius err : ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  P : E →ₗ.[ℂ] E
  selfAdjoint : IsSelfAdjoint P
  basis : HilbertBasis κ ℂ E
  dom : ∀ k, basis k ∈ P.domain
  eigen : ∀ k, P ⟨basis k, dom k⟩ = (actual k : ℂ) • basis k
  finite : ∀ i, {k | |model i - actual k| ≤ radius}.Finite
  v : ι → P.domain
  gram : ‖ContinuousLinearMap.id ℂ _ - gramOperator (fun i => (v i : E))‖ ≤ 3 / 4
  residual : ∀ i, ‖P (v i) - (model i : ℂ) • (v i : E)‖ ≤ err

/-- Extract the injection from the analytic inputs without assuming any
separation of either set of levels. -/
theorem Quasimodes.matching [Fintype ι] {model : ι → ℝ} {actual : κ → ℝ}
    {radius err : ℝ} (q : Quasimodes model actual radius err) (hr : 0 < radius)
    (hsmall : Real.sqrt (Fintype.card ι : ℝ) * err < 1 / 2 * radius) :
    ∃ m : ι ↪ κ, ∀ i, |model i - actual (m i)| ≤ radius := by
  obtain @⟨H, hn, hi, hc, P, hP, b, hd, he, hf, v, hg, hr'⟩ := q
  refine matching_of_quasimodes_locally_finite model actual b (fun i => (v i : H))
    (fun i => P (v i)) hr hsmall ?_ ?_ hr' hf
  · exact frame_of_gram _ (by norm_num) (by norm_num; exact hg)
  · intro i k
    exact weak_eigenvector P hP ⟨b k, hd k⟩ (v i) (he k)

/-- Uniform smallness at radius h^(d+1). For order K = 3d+3 the residual
is bounded by C h^(K+1). A uniform bound on the rescaled number of labels
is enough even if this number grows without bound as h tends to zero. -/
theorem eventually_matching_bound (d : ℕ) (mass C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, h ^ d * (n : ℝ) ≤ mass →
      Real.sqrt (n : ℝ) * (C * h ^ (3 * d + 4)) < 1 / 2 * h ^ (d + 1) := by
  have hlim : Tendsto (fun h : ℝ => mass * |C| * h ^ (d + 3)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := mass * |C|)).mul
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow (d + 3) :
        Tendsto (fun h : ℝ => h ^ (d + 3)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (d + 3))))
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with h hh hl
  change 0 < h at hh
  intro n hn
  have hs : Real.sqrt (n : ℝ) ≤ n := by
    rw [Real.sqrt_le_self_iff]
    rcases Nat.eq_zero_or_pos n with hz | hp
    · simp [hz]
    · right
      exact_mod_cast hp
  calc
    Real.sqrt (n : ℝ) * (C * h ^ (3 * d + 4))
        ≤ (n : ℝ) * (|C| * h ^ (3 * d + 4)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right hs (by positivity))
    _ = h ^ d * (n : ℝ) * |C| * h ^ (d + 3) * h ^ (d + 1) := by
      rw [show 3 * d + 4 = d + (d + 3) + (d + 1) by omega, pow_add, pow_add h d]
      ring
    _ ≤ mass * |C| * h ^ (d + 3) * h ^ (d + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn (abs_nonneg _)) (by positivity)) (by positivity)
    _ < 1 / 2 * h ^ (d + 1) := mul_lt_mul_of_pos_right hl (by positivity)

end BerryTabor.Matching
