module

public import BerryTabor.PhaseBridgeDensity
public import BerryTabor.PhaseBridgeRatio
public import BerryTabor.PhaseBridgeMorse

@[expose] public section


/-!
# Shear compensation in the principal coefficient

In the orthogonal split coordinates, the square of the Jacobian of the
Morse chart is the product of the two shear factors times the ratio of
the angular projection determinants. This fixes the absolute size of
the leading factor while retaining the signature in the Fresnel prefactor.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace

theorem second_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (x : V) :
    fderiv ℝ (fderiv ℝ (fun y => 2 * f y)) x =
      (2 : ℝ) • fderiv ℝ (fderiv ℝ f) x := by
  have he : fderiv ℝ (fun y => 2 * f y) = fun v => (2 : ℝ) • fderiv ℝ f v :=
    funext (scaled_deriv hf)
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  rw [he]
  exact (hd.const_smul (2:ℝ)).fderiv

variable {d : ℕ} {q p : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)

theorem density_ratio (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ u in 𝓝 (project q p t a), ∀ g : E (d+d) → ℝ, ContDiff ℝ ∞ g →
      (g =ᶠ[𝓝 0] fun y =>
        2 * transverse H.S s t u (center q p s (G.z u) + Bilinear.split d y)) →
      ∀ c : Morse.Chart g, (c.density 0)^2 * |(jac q p t (G.z u)).det| =
          (s*t)^d * |(jac q p s (G.z u)).det| := by
  filter_upwards [section_data G H, center_critical G H] with u hu hc g hg he c
  let b := center q p s (G.z u)
  let r := (b.2,u.2)
  let A := block (tangent p H.z r) s t
  let T := transverse H.S s t u
  have ht : ContDiff ℝ ∞ T := smooth_at_parameter hs s t u
  have hd : ContDiff ℝ ∞ (fun x => 2 * T x) := contDiff_const.mul ht
  have hz : fderiv ℝ g 0 = 0 := by
    rw [shift_derivative (Bilinear.split d) (hd.differentiable (by simp) b) he,
      scaled_deriv ht, show fderiv ℝ T b = 0 from hc,smul_zero,ContinuousLinearMap.zero_comp]
  have hA : (c.density 0)^2 * |A.det| = 1 := by
    refine coordinates c hg hz A ?_
    intro x y
    have hess : fderiv ℝ (fderiv ℝ T) b = pair.comp A :=
      hessian (u := u) (b := b) hu.2.1
    rw [shift_hessian (Bilinear.split d) hd he,second_scale ht,hess]
    rfl
  have hj : (s*t)^d * |A.det| * |(jac q p s (G.z u)).det| =
      |(jac q p t (G.z u)).det| := by
    have hv := hessian_density hu.2.1.self_of_nhds.1 H.pos G.pos
    rw [hu.2.2,show Module.finrank ℝ (E d) = d by simp [E]] at hv
    exact hv
  rw [← hj]
  calc
    _ = ((c.density 0)^2 * |A.det|) * ((s*t)^d * |(jac q p s (G.z u)).det|) := by ring
    _ = _ := by rw [hA,one_mul]

end BerryTabor.Canonical.PhaseBridge
