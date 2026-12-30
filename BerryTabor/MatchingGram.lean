module

public import BerryTabor.MatchingOperator

@[expose] public section


/-!
# Gram control from estimates between individual modes

An entrywise error ε yields at most N ε in the Euclidean operator norm.
Consequently the uniform per-pair estimate O(h^(d+1)) already suffices when
the number of retained sites is O(h^(-d)).
-/

noncomputable section

namespace BerryTabor.Matching

open Filter Finset
open scoped Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- From each pair of modes to the norm of the whole Gram error. -/
theorem gram_error_of_entries [DecidableEq ι] (v : ι → E) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ i j, ‖(if i = j then 1 else 0 : ℂ) - inner ℂ (v i) (v j)‖ ≤ ε) :
    ‖ContinuousLinearMap.id ℂ _ - gramOperator v‖ ≤ (Fintype.card ι : ℝ) * ε := by
  let D := ContinuousLinearMap.id ℂ _ - gramOperator v
  let M := (1 : Matrix ι ι ℂ) - Matrix.gram ℂ v
  have hm (i j : ι) : ‖M i j‖ ≤ ε := by
    simpa only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.gram_apply] using hp i j
  apply D.opNorm_le_bound (by positivity)
  intro x
  let N := (Fintype.card ι : ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hx : ∑ i, ‖x i‖ ≤ Real.sqrt N * ‖x‖ := by
    simpa [N, EuclideanSpace.norm_eq] using
      Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ι => (1 : ℝ)) (fun i => ‖x i‖)
  have hrow (i : ι) : ‖D x i‖ ≤ ε * (Real.sqrt N * ‖x‖) := by
    have he : D x i = M.mulVec x.ofLp i := by
      rw [show M = 1 - Matrix.gram ℂ v by rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rw [he, Matrix.mulVec_apply, dotProduct]
    calc
      _ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ε * ‖x j‖ := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hm i j) (norm_nonneg _)
      _ = ε * ∑ j, ‖x j‖ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hε
  rw [EuclideanSpace.norm_eq (D x)]
  calc
    _ ≤ Real.sqrt (∑ _i : ι, (ε * (Real.sqrt N * ‖x‖)) ^ 2) :=
      Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)
    _ = Real.sqrt N * (ε * (Real.sqrt N * ‖x‖)) := by
      rw [sum_const, nsmul_eq_mul, card_univ, Real.sqrt_mul hn, Real.sqrt_sq (by positivity)]
    _ = (Fintype.card ι : ℝ) * ε * ‖x‖ := by
      rw [mul_left_comm _ ε, ← mul_assoc (Real.sqrt N), Real.mul_self_sqrt hn]
      unfold N
      ring

/-- Uniform in the finite label type and Hilbert space, both of which may
change with h. -/
theorem eventually_gram_bound (d : ℕ) {mass C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ {I H : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (v : I → H), h ^ d * (Fintype.card I : ℝ) ≤ mass →
        (∀ i j, ‖(if i = j then 1 else 0 : ℂ) - inner ℂ (v i) (v j)‖ ≤ C * h ^ (d + 1)) →
        ‖ContinuousLinearMap.id ℂ _ - gramOperator v‖ ≤ 3 / 4 := by
  have hlim : Tendsto (fun h : ℝ => mass * C * h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ)))).const_mul (mass * C)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 3 / 4))] with h hh hsmall
  change 0 < h at hh
  intro I H _ _ _ _ v hm hp
  refine (gram_error_of_entries v (by positivity) hp).trans ?_
  calc
    (Fintype.card I : ℝ) * (C * h ^ (d + 1)) =
        h ^ d * (Fintype.card I : ℝ) * C * h := by rw [pow_succ]; ring
    _ ≤ mass * C * h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hC) hh.le
    _ ≤ 3 / 4 := le_of_lt hsmall

end BerryTabor.Matching
