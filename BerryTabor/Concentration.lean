module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# From bounds at mesh points to an almost sure continuum limit

This implements the Borel–Cantelli and interpolation steps of §3. No independence
between scales or between points of one mesh is required. The deviation at a
mesh point may depend on the scale (for instance through conditioning).
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BerryTabor

/-- An exponential mesh size is dominated by a quadratic exponential tail. -/
theorem summable_mesh_bound (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => Real.exp (C * j) * (2 * Real.exp (-c * (j : ℝ)^2)) := by
  apply (Real.summable_exp_neg_nat.mul_left (2 : ℝ)).of_norm_bounded_eventually_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((C + 1) / c))] with j hj
  have hj' : C + 1 ≤ (j : ℝ) * c := (div_le_iff₀ hc).mp hj
  have he : C * j + -c * (j : ℝ)^2 ≤ -(j : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)

variable {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite initial segment where no estimates are available may be discarded.
This also works for a measure of infinite total mass. -/
theorem ae_eventually_outside {s : ℕ → Set Ω} {bound : ℕ → ℝ}
    (hs : Summable bound) (hb : ∀ᶠ j in atTop, μ (s j) ≤ ENNReal.ofReal (bound j)) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ s j := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have hsum : Summable fun j : ℕ => bound (j + N) := (summable_nat_add_iff N).2 hs
  have ht : (∑' j, μ (s (j + N))) ≠ ∞ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun j => hN (j + N) (Nat.le_add_left _ _))
  filter_upwards [ae_eventually_notMem (s := fun j => s (j + N)) ht] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨M + N, fun j hj => ?_⟩
  have h := hM (j - N) (by omega)
  simpa only [Nat.sub_add_cancel (show N ≤ j by omega)] using h

/-- The cardinality hypothesis allows a mesh in any fixed finite number of
shift coordinates, as well as a mesh just in the scale parameter. -/
def ExponentialMesh (mesh : ℕ → Finset α) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in atTop, ((mesh j).card : ℝ) ≤ Real.exp (C * j)

/-- Quadratic decay suffices, even if a stronger power is available in a
specific dimension. Constants and starting scales may depend on the threshold. -/
def MeshTail (μ : Measure Ω) (mesh : ℕ → Finset α) (X : ℕ → α → Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ x ∈ mesh j,
    μ {ω | t ≤ |X j x ω|} ≤ ENNReal.ofReal (2 * Real.exp (-c * (j : ℝ)^2))

/-- Union bound over all points at one scale, followed by Borel–Cantelli. -/
theorem ae_mesh_small_at {mesh : ℕ → Finset α} {X : ℕ → α → Ω → ℝ}
    (hmesh : ExponentialMesh mesh) (htail : MeshTail μ mesh X)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ x ∈ mesh j, |X j x ω| < t := by
  obtain ⟨C, hC⟩ := hmesh
  obtain ⟨c, hc, hbound⟩ := htail t ht
  let s : ℕ → Set Ω := fun j => ⋃ x ∈ mesh j, {ω | t ≤ |X j x ω|}
  have hb : ∀ᶠ j in atTop, μ (s j) ≤
      ENNReal.ofReal (Real.exp (C * j) * (2 * Real.exp (-c * (j : ℝ)^2))) := by
    filter_upwards [hC, hbound] with j hcard hj
    calc
      μ (s j) ≤ ∑ x ∈ mesh j, μ {ω | t ≤ |X j x ω|} :=
        measure_biUnion_finset_le (mesh j) _
      _ ≤ ∑ _x ∈ mesh j, ENNReal.ofReal (2 * Real.exp (-c * (j : ℝ)^2)) :=
        Finset.sum_le_sum hj
      _ = ENNReal.ofReal (((mesh j).card : ℝ) * (2 * Real.exp (-c * (j : ℝ)^2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
  filter_upwards [ae_eventually_outside (summable_mesh_bound C hc) hb] with ω hω
  filter_upwards [hω] with j hj
  exact fun x hx => lt_of_not_ge fun h => hj (Set.mem_iUnion₂.mpr ⟨x, hx, h⟩)

/-- The same full-measure set works for all positive real thresholds. -/
theorem ae_mesh_small {mesh : ℕ → Finset α} {X : ℕ → α → Ω → ℝ}
    (hmesh : ExponentialMesh mesh) (htail : MeshTail μ mesh X) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ j in atTop, ∀ x ∈ mesh j, |X j x ω| < t := by
  have hcount : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ᶠ j in atTop, ∀ x ∈ mesh j,
      |X j x ω| < 1 / ((n : ℝ) + 1) :=
    ae_all_iff.2 fun _ => ae_mesh_small_at hmesh htail (by positivity)
  filter_upwards [hcount] with ω hω
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  filter_upwards [hω n] with j hj
  exact fun x hx => (hj x hx).trans hn

/-- An arbitrary limiting filter allows auxiliary shift parameters. The
interpolation cost may include restoring points discarded on mesh boundaries. -/
theorem ae_tendsto_of_mesh {l : Filter β} {scale : β → ℕ} {mesh : ℕ → Finset α}
    {X : ℕ → α → Ω → ℝ} {Y : Ω → β → ℝ}
    (hscale : Tendsto scale l atTop) (hmesh : ExponentialMesh mesh) (htail : MeshTail μ mesh X)
    (hinterp : ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ y in l, ∃ x ∈ mesh (scale y),
      |Y ω y| ≤ |X (scale y) x ω| + t) :
    ∀ᵐ ω ∂μ, Tendsto (Y ω) l (𝓝 0) := by
  filter_upwards [ae_mesh_small hmesh htail, hinterp] with ω hω hi
  refine Metric.tendsto_nhds.2 fun t ht => ?_
  filter_upwards [hscale.eventually (hω (t / 2) (half_pos ht)), hi (t / 2) (half_pos ht)]
    with y hm hy
  obtain ⟨x, hx, hxy⟩ := hy
  rw [Real.dist_eq, sub_zero]
  linarith only [hm x hx, hxy]

/-- Hypotheses specialized to the difference between the statistic and its
conditional mean. No measurability in the real parameter is assumed. -/
def MeshConcentration (μ : Measure Ω) (stat mean : Ω → ℝ → ℝ) : Prop :=
  ∃ (scale : ℝ → ℕ) (mesh : ℕ → Finset ℝ),
    Tendsto scale (𝓝[>] 0) atTop ∧ ExponentialMesh mesh ∧
    MeshTail μ mesh (fun _ x ω => stat ω x - mean ω x) ∧
    ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ mesh (scale h),
      |stat ω h - mean ω h| ≤ |stat ω x - mean ω x| + t

theorem MeshConcentration.ae_tendsto {stat mean : Ω → ℝ → ℝ}
    (hc : MeshConcentration μ stat mean) :
    ∀ᵐ ω ∂μ, Tendsto (fun h => stat ω h - mean ω h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨scale, mesh, hs, hm, ht, hi⟩ := hc
  exact ae_tendsto_of_mesh (Y := fun ω h => stat ω h - mean ω h) hs hm ht hi

end BerryTabor
