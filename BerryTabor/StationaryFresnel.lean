module

public import BerryTabor.StationaryDamping

@[expose] public section


/-! # Exact Fresnel identity for a Schwartz amplitude of arbitrary signature -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


theorem fresnel {b : Fin m → ℂ} (hb : ∀ i, 0 ≤ (b i).re) (hne : ∀ i, b i ≠ 0) (a : Amp m) :
    (∫ x, a x * gauss b x) =
      prefactor b * ∫ w, (𝓕⁻ a) w * gauss (dual b) w := by
  let g (t : ℝ) (i : Fin m) := b i + t
  have ht (i) : Tendsto (fun t => g t i) (𝓝[>] 0) (𝓝 (b i)) := by
    simpa [g] using (tendsto_const_nhds (x := b i)).add
      (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hr (t : ℝ) (ht : 0 < t) (i) : 0 < (g t i).re := add_pos_of_nonneg_of_pos (hb i) ht
  have hd (i) : Tendsto (fun t => dual (g t) i) (𝓝[>] 0) (𝓝 (dual b i)) :=
    tendsto_const_nhds.div (ht i) (hne i)
  have he (t : ℝ) (h : 0 < t) (i) : 0 ≤ (dual (g t) i).re := by
    rw [dual,← ofReal_pow]
    exact re_div_nonneg (hr t h i).le (sq_nonneg _)
  apply tendsto_nhds_unique_of_eventuallyEq
    (gauss_limit a g ht fun t h i => (hr t h i).le)
    ((prefactor_limit hb hne g ht).mul (gauss_limit (𝓕⁻ a) (dual ∘ g) hd he))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact transfer (hr t ht) a

theorem prefactor_ne_zero {b : Fin m → ℂ} (hb : ∀ i, b i ≠ 0) : prefactor b ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Complex.cpow_ne_zero_iff.mpr (.inl
    (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (hb i)))

end BerryTabor.Stationary
