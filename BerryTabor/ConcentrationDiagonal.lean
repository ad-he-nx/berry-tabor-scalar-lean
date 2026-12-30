module

public import BerryTabor.ConcentrationScales

@[expose] public section


/-!
# Simultaneously weighting countably many charts

The nth chart is scaled to be small up to order max(N,n), where N is a
prescribed finite order. For any fixed derivative k, the remaining chart
tail has a geometric bound. The weights are strictly positive and are
chosen independently of the background and of h.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Probe.Series

variable {ι : Type*} {U : ℕ → ι → Type*} [∀ n i, TopologicalSpace (U n i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S : ∀ n : ℕ, Series (U n) E) (N : ℕ) {ε : ℝ}

def allowance (ε : ℝ) (n : ℕ) : ℝ := (ε / 4) * ((1 : ℝ)/2)^n

lemma allowance_summable (ε : ℝ) : Summable (allowance ε) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _

lemma allowance_sum (ε : ℝ) : ∑' n, allowance ε n = ε / 2 := by
  unfold allowance
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

def orderCost (n k : ℕ) : ℝ := ∑' i, |(S n).bound k i|

lemma orderCost_nonneg (n k : ℕ) : 0 ≤ orderCost S n k :=
  tsum_nonneg fun _ => abs_nonneg _

def chartScale (ε : ℝ) (n : ℕ) : ℝ :=
  allowance ε n / (1 + ∑ k ∈ Finset.range (max N n + 1), orderCost S n k)

lemma chartScale_pos (hε : 0 < ε) (n : ℕ) : 0 < chartScale S N ε n := by
  have hsum : 0 ≤ ∑ k ∈ Finset.range (max N n + 1), orderCost S n k :=
    Finset.sum_nonneg fun k _ => orderCost_nonneg S n k
  unfold chartScale allowance
  positivity

lemma chartScale_bound (hε : 0 < ε) {n k : ℕ} (hk : k ≤ max N n) :
    chartScale S N ε n * orderCost S n k ≤ allowance ε n := by
  let L := ∑ l ∈ Finset.range (max N n + 1), orderCost S n l
  have hc : orderCost S n k ≤ L := Finset.single_le_sum (f := orderCost S n)
    (fun l _ => orderCost_nonneg S n l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hl := (orderCost_nonneg S n k).trans hc
  calc
    _ ≤ chartScale S N ε n * (1 + L) :=
      mul_le_mul_of_nonneg_left (by linarith) (chartScale_pos S N hε n).le
    _ = _ := div_mul_cancel₀ _ (show (1 : ℝ) + L ≠ 0 by positivity)

lemma scaled_rows_summable (hε : 0 < ε) (k : ℕ) :
    Summable fun n => chartScale S N ε n * orderCost S n k := by
  apply (allowance_summable ε).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (chartScale_pos S N hε n).le (orderCost_nonneg S n k))]
  exact chartScale_bound S N hε (hn.trans (le_max_right _ _))

def weightedBound (ε : ℝ) (k : ℕ) (z : ℕ × ι) : ℝ :=
  chartScale S N ε z.1 * |(S z.1).bound k z.2|

lemma weightedBound_summable (hε : 0 < ε) (k : ℕ) : Summable (weightedBound S N ε k) := by
  refine (summable_prod_of_nonneg (fun z =>
    mul_nonneg (chartScale_pos S N hε z.1).le (abs_nonneg _))).mpr ⟨?_, ?_⟩
  · intro n
    exact ((S n).summable k).abs.mul_left (chartScale S N ε n)
  · simp only [tsum_mul_left]
    exact scaled_rows_summable S N hε k

/-- All charts are superposed into a single smooth realization. -/
def diagonal (hε : 0 < ε) : Series (fun z : ℕ × ι => U z.1 z.2) E where
  term z u := chartScale S N ε z.1 • (S z.1).term z.2 u
  smooth z u := ((S z.1).smooth z.2 u).const_smul (chartScale S N ε z.1)
  joint k z := by
    have he (u : U z.1 z.2) (x : E) :
        iteratedFDeriv ℝ k (chartScale S N ε z.1 • (S z.1).term z.2 u) x =
          chartScale S N ε z.1 • iteratedFDeriv ℝ k ((S z.1).term z.2 u) x :=
      iteratedFDeriv_const_smul_apply (((S z.1).smooth z.2 u).of_le (by simp)).contDiffAt
    simp_rw [he]
    exact (continuous_const (y := chartScale S N ε z.1)).smul ((S z.1).joint k z.2)
  bound := weightedBound S N ε
  summable := weightedBound_summable S N hε
  estimate k z u x := by
    rw [iteratedFDeriv_const_smul_apply (((S z.1).smooth z.2 u).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (chartScale_pos S N hε z.1).le]
    exact mul_le_mul_of_nonneg_left (((S z.1).estimate k z.2 u x).trans (le_abs_self _))
      (chartScale_pos S N hε z.1).le

/-- Every realization is in the prescribed C^N neighborhood. -/
theorem diagonal_small (hε : 0 < ε) (ξ : ∀ z : ℕ × ι, U z.1 z.2) {k : ℕ}
    (hk : k ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ k ((diagonal S N hε).realization ξ).val x‖ < ε := by
  apply ((diagonal S N hε).realization_bound ξ k x).trans_lt
  change (∑' z, weightedBound S N ε k z) < ε
  rw [(weightedBound_summable S N hε k).tsum_prod]
  simp only [weightedBound, tsum_mul_left]
  refine ((scaled_rows_summable S N hε k).tsum_le_tsum
    (fun n => chartScale_bound S N hε (hk.trans (le_max_left N n)))
    (allowance_summable ε)).trans_lt ?_
  rw [allowance_sum]
  exact half_lt_self hε

end BerryTabor.Probe.Series
