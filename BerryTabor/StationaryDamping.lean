module

public import BerryTabor.StationaryGaussian

@[expose] public section


/-! # Removal of Gaussian damping by dominated convergence -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


variable {b : Fin m → ℂ}

theorem norm_gauss_le (hb : ∀ i, 0 ≤ (b i).re) (x : E m) : ‖gauss b x‖ ≤ 1 := by
  rw [gauss,Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re,neg_nonpos,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (hb i) (sq_nonneg _)

theorem re_div_nonneg {z : ℂ} (hz : 0 ≤ z.re) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ((x:ℂ)/z).re := by
  rw [Complex.div_re, ofReal_re,ofReal_im,zero_mul,zero_div,add_zero]
  exact div_nonneg (mul_nonneg hx hz) (normSq_nonneg _)

theorem gauss_limit (a : Amp m) (g : ℝ → Fin m → ℂ)
    (ht : ∀ i, Tendsto (fun t => g t i) (𝓝[>] 0) (𝓝 (b i)))
    (hr : ∀ t, 0 < t → ∀ i, 0 ≤ (g t i).re) :
    Tendsto (fun t => ∫ x, a x * gauss (g t) x) (𝓝[>] 0) (𝓝 (∫ x, a x * gauss b x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖a x‖)
  · filter_upwards with t
    apply Continuous.aestronglyMeasurable
    have hc : Continuous a := a.continuous
    unfold gauss
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_gauss_le (hr t ht) x)
  · exact a.integrable.norm
  · filter_upwards with x
    refine tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp ?_)
    exact (tendsto_finsetSum _ fun i _ => (ht i).mul_const _).neg

theorem prefactor_limit (hb : ∀ i, 0 ≤ (b i).re) (hne : ∀ i, b i ≠ 0)
    (g : ℝ → Fin m → ℂ) (ht : ∀ i, Tendsto (fun t => g t i) (𝓝[>] 0) (𝓝 (b i))) :
    Tendsto (fun t => prefactor (g t)) (𝓝[>] 0) (𝓝 (prefactor b)) := by
  apply tendsto_finsetProd
  intro i _
  exact (Complex.continuousAt_cpow_const_of_re_pos
    (.inl (re_div_nonneg (hb i) Real.pi_pos.le)) (by norm_num : 0 < (1/2:ℂ).re)).tendsto.comp
      (tendsto_const_nhds.div (ht i) (hne i))

end BerryTabor.Stationary
