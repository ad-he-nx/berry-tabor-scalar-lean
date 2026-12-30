module

public import BerryTabor.StationaryFresnel
public import BerryTabor.StationaryLaplace

@[expose] public section


/-! # Exact dual evolution and normalized oscillatory integral -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform RealInnerProductSpace
open Complex hiding exp continuous_exp

variable {m : ℕ}


def width (q : Fin m → ℝ) (h : ℝ) (i : Fin m) : ℂ := -I * π * q i / h

def evolve (q : Fin m → ℝ) (a : Amp m) (h : ℝ) : ℂ :=
  ∫ w, (𝓕⁻ a) w * cexp (h * multiplier q w)

def integral (q : Fin m → ℝ) (a : Amp m) (h : ℝ) : ℂ :=
  (∫ x, a x * cexp (I * π * form q x / h)) / prefactor (width q h)

variable {q : Fin m → ℝ} {h : ℝ}

theorem width_ne (hq : ∀ i, q i ≠ 0) (hh : h ≠ 0) (i : Fin m) : width q h i ≠ 0 := by
  have hp := Real.pi_ne_zero
  have h' := hq i
  unfold width
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (ofReal_ne_zero.mpr hp)) (ofReal_ne_zero.mpr h')) (ofReal_ne_zero.mpr hh)

theorem width_re (q : Fin m → ℝ) (h : ℝ) (i) : (width q h i).re = 0 := by
  simp [width,div_re,mul_re]

theorem width_phase (q : Fin m → ℝ) (h : ℝ) (x : E m) :
    gauss (width q h) x = cexp (I * π * form q x / h) := by
  simp only [gauss,width,form,ofReal_sum,ofReal_mul,ofReal_pow,Finset.mul_sum,
    Finset.sum_div,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem width_dual (q : Fin m → ℝ) (h : ℝ) (w : E m) :
    gauss (dual (width q h)) w = cexp (h * multiplier q w) := by
  simp only [gauss,dual,width,multiplier,form,ofReal_sum,ofReal_mul,ofReal_pow,ofReal_inv,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,Complex.inv_I]
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem integral_eq_evolve (hq : ∀ i, q i ≠ 0) (hh : h ≠ 0) (a : Amp m) :
    integral q a h = evolve q a h := by
  have hn := width_ne hq hh
  have he := fresnel (fun i => (width_re q h i).ge) hn a
  simp only [width_phase,width_dual] at he
  rw [integral,he,mul_div_cancel_left₀ _ (prefactor_ne_zero hn)]
  rfl

end BerryTabor.Stationary
