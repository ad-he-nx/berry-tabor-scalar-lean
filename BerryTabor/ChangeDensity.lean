module

public import BerryTabor.ChangeDensitySection
public import BerryTabor.PhaseBridgeAmplitude

@[expose] public section


/-!
# Exact positive transverse density in nonlinear configuration coordinates

For every Morse chart, the squared Jacobian is the ratio of the two
mixed projection determinants times both shear factors and the inverse
configuration Jacobian. Thus the extra factor is exactly compensated by
the half-density in the configuration change of variables.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (jac shift_derivative shift_hessian second_scale scaled_deriv coordinates)

variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator Q P a s) (F : E d → E d)

/-- This statement is independent of the shear path, the choice of Morse
chart and the choice of square roots in the oscillatory prefactor. -/
theorem density_ratio (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ u in 𝓝 (project q p t a), ∀ g : E (d+d) → ℝ, ContDiff ℝ ∞ g →
      (g =ᶠ[𝓝 0] fun y =>
        2 * transverse F H.S s t u (center q Q P s (G.z u) + Bilinear.split d y)) →
      ∀ c : Morse.Chart g, (c.density 0)^2 *
        (|(fderiv ℝ F (q (G.z u))).det| * |(jac q p t (G.z u)).det|) =
          (s*t)^d * |(jac Q P s (G.z u)).det| := by
  filter_upwards [density_section G H hf hs,critical_section G H hf hs] with u hu hc g hg he c
  let b := center q Q P s (G.z u)
  let T := transverse F H.S s t u
  have ht : ContDiff ℝ ∞ T := joint_smooth hf.smooth hs s t u.1 u.2
  have hd : ContDiff ℝ ∞ (fun x => 2 * T x) := contDiff_const.mul ht
  have hz : fderiv ℝ g 0 = 0 := by
    rw [shift_derivative (Bilinear.split d) (hd.differentiable (by simp) b) he,
      scaled_deriv ht, show fderiv ℝ T b = 0 from hc.1,smul_zero,ContinuousLinearMap.zero_comp]
  obtain ⟨A,hess⟩ := pair_representation (fderiv ℝ (fderiv ℝ T) b)
  have hA : (c.density 0)^2 * |A.det| = 1 := by
    refine coordinates c hg hz A ?_
    intro x y
    rw [shift_hessian (Bilinear.split d) hd he,second_scale ht,hess]
    rfl
  have hj := hu A hess
  rw [show Module.finrank ℝ (E d) = d by simp [E]] at hj
  rw [← hj]
  calc
    _ = ((c.density 0)^2 * |A.det|) * ((s*t)^d * |(jac Q P s (G.z u)).det|) := by ring
    _ = _ := by rw [hA,one_mul]

end BerryTabor.Canonical.Transport
