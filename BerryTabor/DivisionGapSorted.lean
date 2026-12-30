module

public import BerryTabor.DivisionGapBijection

@[expose] public section


/-!
# Empirical tail of the sorted sequence of unfolded levels

The numerator explicitly counts consecutive pairs, with possible
ties. The denominator is the number of such pairs. The real ratio
is set to zero when there is no pair to count.
-/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}


def consecutive (X : Spectrum) (F : ℝ → ℝ) (ε t : ℝ) :=
  ((adjacent X F (ordering X F) (ε*t)).card : ℝ) / ((Fintype.card X.Label - 1 : ℕ) : ℝ)

theorem consecutive_eq (X : Spectrum) (F : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    consecutive X F ε t = tail X F (ε*t) / (X.size - 1) := by
  rw [consecutive,tail_sorted (ordering_mono X F) (mul_nonneg hε ht)]
  by_cases h : 1 ≤ Fintype.card X.Label
  · rw [Nat.cast_sub h,Nat.cast_one]
    rfl
  have he : Fintype.card X.Label = 0 := by omega
  have hh : adjacent X F (ordering X F) (ε*t) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have hl := (mem_adjacent.mp hi).1
    omega
  simp [hh]

variable (hu : u < v)
    (hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, F ((Z h).level i) ∈ Icc u v)
    (hp : Tendsto (fun h => weylOrigin F hu (Z h) d h) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))
    (hc : Tendsto (fun h : ℝ => h^d * (Z h).size) (𝓝[>] 0) (𝓝 (v-u)))
variable [NeZero d]

include hu hw hp hc in
theorem sorted (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ => consecutive (Z h) F (h^d) t) (𝓝[>] 0) (𝓝 (Real.exp (-t))) := by
  refine (empirical hu hw hp hc t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (h₀ : 0 < h)
  exact (consecutive_eq _ _ (pow_pos h₀ d).le ht).symm

end BerryTabor.Gap
