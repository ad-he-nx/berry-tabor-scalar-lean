module

public import BerryTabor.DivisionGapDifference
public import BerryTabor.DivisionGapLimit

@[expose] public section


/-!
# Secant bounds in the unfolded units

Only nonnegative thresholds are used. At zero the lower bound is
one-sided, as coincident eigenvalues are allowed.
-/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}


def law (w t : ℝ) := w * (1-Real.exp (-t))

theorem law_derivative (w t : ℝ) :
    HasDerivAt (law w) (w * Real.exp (-t)) t := by
  simpa [law] using! ((hasDerivAt_id' t).neg.exp.const_sub (1:ℝ)).const_mul w

def rescaled (s : Finset ℝ) (ε t : ℝ) := length s (ε*t)

theorem slope_bounds (s : Finset ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hab : a < b) :
    ε * count s (ε*b) ≤ slope (rescaled s ε) a b ∧
    slope (rescaled s ε) a b - ε ≤ ε * count s (ε*a) := by
  obtain ⟨hl,hu⟩ := length_bounds s (mul_nonneg hε ha)
    (mul_le_mul_of_nonneg_left hab.le hε)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hab),sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr hab)]
  unfold rescaled
  constructor <;> linarith

variable (hu : u < v)
    (hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, F ((Z h).level i) ∈ Icc u v)
    (hp : Tendsto (fun h => weylOrigin F hu (Z h) d h) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))

variable [NeZero d]

include hu hp hw in
theorem slope_limit (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun h => slope (rescaled (values (Z h) F) (h^d)) a b) (𝓝[>] (0:ℝ))
      (𝓝 (slope (law (v-u)) a b)) := by
  simp only [slope_def_field]
  exact ((length_limit hu hw hp b hb).sub (length_limit hu hw hp a ha)).div_const _

end BerryTabor.Gap
