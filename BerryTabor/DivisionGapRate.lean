module

public import BerryTabor.DivisionGapSecant

@[expose] public section


/-! # Convergence of positive gap counts per unit unfolded length -/
noncomputable section
namespace BerryTabor.Gap
open MeasureTheory Set Topology Filter
open scoped ENNReal Classical
variable {s : Finset ℝ} {a b u v x y r t : ℝ} {d : ℕ} {F : ℝ → ℝ}
    {Z : ℝ → Spectrum}


theorem tail_le (X : Spectrum) (F : ℝ → ℝ) (r : ℝ) : tail X F r ≤ X.size := by
  unfold tail count Spectrum.size
  exact_mod_cast ((Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (le_of_eq Finset.card_univ)))

variable (hu : u < v)
    (hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, F ((Z h).level i) ∈ Icc u v)
    (hp : Tendsto (fun h => weylOrigin F hu (Z h) d h) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw))
    (hc : Tendsto (fun h : ℝ => h^d * (Z h).size) (𝓝[>] 0) (𝓝 (v-u)))
variable [NeZero d]


include hu hw hp in
theorem eventual_lower (ht : 0 ≤ t) (ha : a < (v-u)*Real.exp (-t)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, a < h^d * tail (Z h) F (h^d*t) := by
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp (law_derivative (v-u) t)).2
  obtain ⟨y,hy,hy'⟩ := ((he.eventually (lt_mem_nhds ha)).and
    (show ∀ᶠ y : ℝ in 𝓝[>] t, t < y from self_mem_nhdsWithin)).exists
  have hn := (slope_limit hu hw hp ht (ht.trans hy'.le)).sub (power_limit d)
  rw [sub_zero] at hn
  filter_upwards [hn.eventually (lt_mem_nhds hy),self_mem_nhdsWithin]
    with h hh (h₀ : 0 < h)
  exact lt_of_lt_of_le hh (slope_bounds _ (pow_pos h₀ d).le ht hy').2


include hu hw hp in
theorem eventual_upper (ht : 0 < t) (hb : (v-u)*Real.exp (-t) < b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * tail (Z h) F (h^d*t) < b := by
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp (law_derivative (v-u) t)).1
  have he' : ∀ᶠ y : ℝ in 𝓝[<] t, y < t ∧ 0 < y := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds ht)]
      with y h h' using ⟨h,h'⟩
  obtain ⟨y,hy,hy',hy₀⟩ := ((he.eventually (gt_mem_nhds hb)).and he').exists
  change slope (law (v-u)) t y < b at hy
  rw [slope_comm] at hy
  have hn := slope_limit hu hw hp hy₀.le ht.le
  filter_upwards [hn.eventually (gt_mem_nhds hy),self_mem_nhdsWithin]
    with h hh (h₀ : 0 < h)
  exact lt_of_le_of_lt (slope_bounds _ (pow_pos h₀ d).le hy₀.le hy').1 hh

include hu hw hp hc in
theorem rate (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun h => h^d * tail (Z h) F (h^d*t)) (𝓝[>] (0:ℝ))
      (𝓝 ((v-u)*Real.exp (-t))) := by
  refine tendsto_order.mpr ⟨fun _ ha => eventual_lower hu hw hp ht ha,fun b hb => ?_⟩

  rcases ht.eq_or_lt with h|h
  · subst t
    simp only [neg_zero,Real.exp_zero,mul_one] at hb
    filter_upwards [hc.eventually (gt_mem_nhds hb),self_mem_nhdsWithin]
      with x hx (h₀ : 0 < x)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tail_le _ _ _) (pow_pos h₀ d).le) hx
  exact eventual_upper hu hw hp h hb

end BerryTabor.Gap
