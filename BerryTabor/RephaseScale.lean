module

public import BerryTabor.RephaseTransport
public import BerryTabor.ChangeDensitySmooth

@[expose] public section


/-!
# Shear normalization and the transition factor

After column normalization the explicit powers of the two shears
cancel. The positive coefficient is the square root of the ratio of
the mixed Jacobians divided by the configuration Jacobian.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (jac)
variable {d : ℕ} {q p Q P : E d × E d → E d}
    {s t : ℝ} {a : E d × E d} {F : E d → E d}
    {w : E d → ℂ} {A : Input d → ℂ}

def scale (d : ℕ) (s t : ℝ) : ℝ := Real.sqrt (t^d) / Real.sqrt (s^d)

def magnitude (q p Q P : E d × E d → E d) (F : E d → E d)
    (s t : ℝ) (x : E d × E d) : ℝ :=
  Real.sqrt (|(jac Q P s x).det| / (|(fderiv ℝ F (q x)).det| * |(jac q p t x).det|))

def factor (q p Q P : E d × E d → E d) (F : E d → E d)
    (s t : ℝ) (w : E d → ℂ) (x : E d × E d) : ℂ :=
  (signatureFactor q p Q P s t x : ℂ) * (magnitude q p Q P F s t x : ℂ) * w (q x)

theorem column_ratio {h : ℝ} (d : ℕ) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) :
    columnScale d t h * (scale d s t : ℂ) = columnScale d s h := by
  simp only [columnScale,scale,mul_pow,Real.sqrt_mul (pow_nonneg ht.le d),
    Real.sqrt_mul (pow_nonneg hs.le d),← Complex.ofReal_mul]
  congr 1
  field_simp

theorem scalar_magnitude {m A B : ℝ} (hs : 0 < s) (ht : 0 < t) (hm : 0 < m)
    (hA : 0 < A) (he : m^2 * A = (s*t)^d * B) :
    scale d s t * ((t^d)⁻¹ * m) = Real.sqrt (B / A) := by
  have hh : (scale d s t * ((t^d)⁻¹ * m))^2 = B / A := by
    rw [scale,mul_pow,div_pow,Real.sq_sqrt (pow_nonneg ht.le d),
      Real.sq_sqrt (pow_nonneg hs.le d),mul_pow,inv_pow]
    rw [mul_pow] at he
    field_simp
    linear_combination he
  rw [← hh,Real.sqrt_sq (by unfold scale; positivity)]

theorem scale_multiplier {x : E d × E d} {m : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hm : 0 < m)
    (hF : (fderiv ℝ F (q x)).det ≠ 0) (hJ : (jac q p t x).det ≠ 0)
    (hr : Ratio q p Q P F s t x m) :
    (scale d s t : ℂ) * (multiplier q p Q P s t x * (m:ℂ)) =
    (signatureFactor q p Q P s t x : ℂ) * (magnitude q p Q P F s t x : ℂ) := by
  have he := scalar_magnitude hs ht hm
    (mul_pos (abs_pos.mpr hF) (abs_pos.mpr hJ)) (show m^2 * _ = (s*t)^d * _ from hr)
  unfold magnitude multiplier
  rw [← he]
  push_cast
  ring

def rescale (c : ℂ) (A : Input d → ℂ) (u : Input d) := c * A u

theorem rescale_properties (c : ℂ) (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    ContDiff ℝ ∞ (rescale c A) ∧ HasCompactSupport (rescale c A) ∧
      tsupport (rescale c A) ⊆ tsupport A :=
  ⟨contDiff_const.mul ha,hc.mul_left,closure_mono (fun _ hu => right_ne_zero_of_mul hu)⟩

theorem rescale_state (S : E d × E d → ℝ) (t : ℝ) (c : ℂ) (A : Input d → ℂ)
    (h : ℝ) (J x : E d) :
    state S t (rescale c A) h J x = c * state S t A h J x := by
  simp only [state,Left.wave,rescale,mul_assoc,integral_const_mul]

end BerryTabor.Canonical.Transport.Rephase
