module

public import BerryTabor.RareSmallBlocks
public import BerryTabor.ConcentrationScales
public import BerryTabor.ConcentrationMesh

@[expose] public section


/-!
# Rates for the dyadic exposure used in the perturbation

The amplitude is a fixed positive multiple of 2^(-j/4), the width a fixed
positive multiple of 1/j². All limits are along positive real h.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace BerryTabor.Rare.Scale

def A (a h : ℝ) := a * Probe.amplitude (dyadicScale h)
def width (β h : ℝ) := β / (dyadicScale h : ℝ)^2
def depth (h : ℝ) := dyadicScale h + 1

lemma amplitude_four (j : ℕ) : Probe.amplitude j ^ 4 = dyadic j := by
  unfold Probe.amplitude dyadic
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show -(j : ℝ) / 4 * (↑(4 : ℕ) : ℝ) = -(j : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]

lemma band : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 ∧ h ∈ dyadicBand (dyadicScale h) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hp hs
  exact ⟨hp,le_of_lt hs,dyadicScale_mem hp (le_of_lt hs)⟩

lemma pow_amp_limit (p : ℕ) :
    Tendsto (fun h => (dyadicScale h : ℝ)^p * Probe.amplitude (dyadicScale h))
      (𝓝[>] 0) (𝓝 0) :=
  (Probe.summable_pow_amplitude p).tendsto_atTop_zero.comp dyadicScale_tendsto

lemma amp_limit :
    Tendsto (fun h => Probe.amplitude (dyadicScale h)) (𝓝[>] 0) (𝓝 0) := by
  simpa using pow_amp_limit 0

lemma h_over {a : ℝ} (ha : 0 < a) (p : ℕ) :
    Tendsto (fun h => (dyadicScale h : ℝ)^p * (h / A a h))
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h => ((dyadicScale h : ℝ)^p * Probe.amplitude (dyadicScale h)) *
      Probe.amplitude (dyadicScale h)^2 / a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((pow_amp_limit p).mul (amp_limit.pow 2)).div_const a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [band] with h hh
    exact mul_nonneg (by positivity) (div_nonneg hh.1.le
      (mul_pos ha (Probe.amplitude_pos _)).le)
  · filter_upwards [band] with h hh
    have hu := hh.2.2.2
    rw [← amplitude_four] at hu
    have ha' := Probe.amplitude_pos (dyadicScale h)
    unfold A
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu
      (mul_pos ha ha').le) (by positivity)).trans_eq ?_
    field_simp

lemma h_over_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h => h / A a h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h => Probe.amplitude (dyadicScale h)^2 / a^2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (amp_limit.pow 2).div_const (a^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [band] with h hh
    exact div_nonneg hh.1.le (sq_nonneg _)
  · filter_upwards [band] with h hh
    have hu := hh.2.2.2
    rw [← amplitude_four] at hu
    have ha' := Probe.amplitude_pos (dyadicScale h)
    unfold A
    refine (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans_eq ?_
    field_simp

lemma pair_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h => (depth h : ℝ) * (h / A a h)) (𝓝[>] 0) (𝓝 0) := by
  simpa [depth, add_mul] using (h_over ha 1).add (h_over ha 0)

lemma width_limit (β : ℝ) : Tendsto (width β) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp dyadicScale_tendsto
  have hi : Tendsto (fun h => (dyadicScale h : ℝ)⁻¹) (𝓝[>] 0) (𝓝 0) := ht.inv_tendsto_atTop
  unfold width
  simpa [div_eq_mul_inv] using (hi.pow 2).const_mul β

lemma energy_limit {a : ℝ} (ha : 0 < a) (n : ℕ) (K : ℝ) :
    Tendsto (fun h => K / A a h ^ 2 * h^(n+2)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hu := ((h_over_sq ha).mul (ht.pow (n+1))).const_mul K
  convert hu using 1
  · ext h
    ring
  · simp

lemma cell_limit {a : ℝ} (ha : 0 < a) (D : ℝ) :
    Tendsto (fun h => D * h / A a h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_div_assoc] using (h_over_sq ha).const_mul D

lemma face_limit {a : ℝ} (ha : 0 < a) (β C F : ℝ) :
    Tendsto (fun h => C / A a h * (F * h / width β h)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (h_over ha 2).const_mul (C * F / β)
  convert ht using 1
  · ext h
    unfold width
    rw [div_div_eq_mul_div]
    ring
  · simp

lemma slice_limit (β S : ℝ) (n : ℕ) :
    Tendsto (fun h => S * width β h ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((width_limit β).pow (n+1)).const_mul S

/-- After sufficiently many scales, the amplitude dominates h^(d-1) and
the perturbation derivatives are small enough for two-site exposure. -/
lemma eventually_regular {a κ β : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hβ : 0 < β)
    (n : ℕ) (D : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ width β h ≤ 1 ∧ h ≤ width β h ∧ h^(n+1) ≤ A a h ∧
      h * D ≤ κ / 16 * A a h ∧ Grid.radius (width β h) (depth h) < h := by
  have ht : Tendsto (fun h => h / A a h) (𝓝[>] 0) (𝓝 0) := by simpa using h_over ha 0
  have hs : Tendsto (fun h => h * D / A a h) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_mul_eq_mul_div] using ht.mul_const D
  have hu : Tendsto (fun h : ℝ => h * (dyadicScale h : ℝ)^2) (𝓝[>] 0) (𝓝 0) := by
    convert (h_over ha 2).mul (amp_limit.const_mul a) using 1
    · ext h
      have hp := Probe.amplitude_pos (dyadicScale h)
      unfold A
      field_simp
    · simp
  filter_upwards [band, ht.eventually (gt_mem_nhds zero_lt_one),
    hs.eventually (gt_mem_nhds (show (0 : ℝ) < κ / 16 by positivity)),
    hu.eventually (gt_mem_nhds hβ), (width_limit β).eventually (gt_mem_nhds zero_lt_one),
    dyadicScale_tendsto.eventually (eventually_gt_atTop 0)] with h hh h1 h2 h3 h4 h5
  have hA : 0 < A a h := mul_pos ha (Probe.amplitude_pos _)
  have hj : 0 < (dyadicScale h : ℝ) := by exact_mod_cast h5
  refine ⟨hh.1, le_of_lt h4, (le_div_iff₀ (by positivity)).2 (le_of_lt h3), ?_,
    (div_le_iff₀ hA).1 (le_of_lt h2), ?_⟩
  · have hsmall := (div_lt_one hA).1 h1
    rw [pow_succ]
    exact (mul_le_of_le_one_left hh.1.le (pow_le_one₀ hh.1.le hh.2.1)).trans hsmall.le
  · unfold Grid.radius depth
    rw [one_div_pow]
    exact (mul_le_of_le_one_left (dyadic_pos _).le (le_of_lt h4)).trans_lt hh.2.2.1

/-- The rates of the density and face estimates from the perturbation.
The projection discrepancy T does not require a prescribed rate. -/
def firstEstimates {a β K C D V F S : ℝ} {T : ℝ → ℝ} {n : ℕ} {M : ℝ → Model}
    {B : Band} {ρ : ℝ → ℝ} (ha : 0 < a) (ht : Tendsto T (𝓝[>] 0) (𝓝 0))
    (hc : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty ((M h).CellInput B ρ (h^(n+2)) (K / A a h ^ 2)
        (C / A a h) (D * h / A a h ^ 2) V (F * h / width β h) (S * width β h^(n+1)) (T h))) :
    Model.FirstEstimates B ρ (n+2) M where
  V := V
  K h := K / A a h ^ 2
  C h := C / A a h
  D h := D * h / A a h ^ 2
  F h := F * h / width β h
  S h := S * width β h^(n+1)
  T := T
  translation := energy_limit ha n K
  faces := face_limit ha β C F
  variation := cell_limit ha D
  slice := slice_limit β S n
  projection := ht
  cells := hc

end BerryTabor.Rare.Scale
