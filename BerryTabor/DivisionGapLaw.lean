module

public import BerryTabor.DivisionGapRate

@[expose] public section


/-!
# Empirical nearest-neighbour spacing distribution

For each threshold t ≥ 0, the proportion of consecutive unfolded
gaps longer than t tends to exp(-t). Equal levels contribute zero
gaps and are retained in the denominator. The proof uses the weak
point-process law and the first-order total count on the same band.
-/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}

variable (hu : u < v)
    (hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, F ((Z h).level i) ∈ Icc u v)
    (hp : Tendsto (fun h => weylOrigin F hu (Z h) d h) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))
    (hc : Tendsto (fun h : ℝ => h^d * (Z h).size) (𝓝[>] 0) (𝓝 (v-u)))
variable [NeZero d]


include hu hw hp hc in
theorem empirical (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ => tail (Z h) F (h^d*t) / ((Z h).size - 1))
      (𝓝[>] 0) (𝓝 (Real.exp (-t))) := by
  have hh := hc.sub (power_limit d)
  rw [sub_zero] at hh
  have he := (rate hu hw hp hc t ht).div hh (sub_pos.mpr hu).ne'
  rw [mul_comm (v-u),mul_div_cancel_right₀ _ (sub_pos.mpr hu).ne'] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (h₀ : 0 < h)
  change h^d * tail (Z h) F (h^d*t) / (h^d * (Z h).size - h^d) = _
  rw [← mul_sub_one,mul_div_mul_left _ _ (pow_pos h₀ d).ne']

end BerryTabor.Gap
