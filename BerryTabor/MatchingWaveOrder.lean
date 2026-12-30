module

public import BerryTabor.MatchingWave

@[expose] public section


/-!
# Reading a coefficient from a finite semiclassical expansion

The coefficients may depend on h provided each has a limit. This allows
sampling the symbol along a shifted sequence of lattice midpoints.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Filter Topology

theorem leading_zero {K s : ℕ} (hs : s < K) {a : ℕ → ℝ → ℂ} {b : ℕ → ℂ}
    (ht : ∀ i, Tendsto (a i) (𝓝[>] (0:ℝ)) (𝓝 (b i)))
    (ha : ∀ i < s, ∀ h, a i h = 0) {C : ℝ}
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖∑ i ∈ Finset.range K, (h:ℂ)^i * a i h‖ ≤ C * h^K) :
    b s = 0 := by
  let T (i : ℕ) (h : ℝ) := if s ≤ i then (h:ℂ)^(i-s) * a i h else 0
  let R (i : ℕ) := if s ≤ i then (0:ℂ)^(i-s) * b i else 0
  have ht₀ : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht' : Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht₀
  have hl (i : ℕ) : Tendsto (T i) (𝓝[>] (0:ℝ)) (𝓝 (R i)) := by
    by_cases h : s ≤ i
    · simp only [T,R,h,ite_true]
      exact (ht'.pow _).mul (ht i)
    simp only [T,R,h,ite_false]
    exact tendsto_const_nhds
  have hsum : ∑ i ∈ Finset.range K, R i = b s := by
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr hs)]
    · simp [R]
    intro i _ hi
    by_cases h : s ≤ i
    · simp [R,h,zero_pow (show i-s ≠ 0 by omega)]
    simp [R,h]
  have hu := tendsto_finsetSum (Finset.range K) (fun i _ => hl i)
  rw [hsum] at hu
  have hu' : Tendsto (fun h => C * h^(K-s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (show K-s ≠ 0 by omega),mul_zero] using
      (ht₀.pow (K-s)).const_mul C
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖∑ i ∈ Finset.range K, T i h‖ ≤ C * h^(K-s) := by
    filter_upwards [he,self_mem_nhdsWithin] with h hh (hp : 0 < h)
    have hmul : (h:ℂ)^s * (∑ i ∈ Finset.range K, T i h) =
        ∑ i ∈ Finset.range K, (h:ℂ)^i * a i h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hsi : s ≤ i
      · simp only [T,ite_eq_left hsi]
        rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hsi]
      simp only [T,hsi,ite_false,ha i (lt_of_not_ge hsi),mul_zero]
    apply le_of_mul_le_mul_left _ (pow_pos hp s)
    rw [← hmul,norm_mul,norm_pow,Complex.norm_of_nonneg hp.le] at hh
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hs.le]
    exact hh
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hu.norm hu' hb)

end BerryTabor.Toroidal
