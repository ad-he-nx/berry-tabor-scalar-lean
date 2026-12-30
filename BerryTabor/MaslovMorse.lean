module

public import BerryTabor.MaslovBlock
public import BerryTabor.PhaseBridgeAmplitude

@[expose] public section


/-!
# Inertia of the actual mixed stationary-phase chart

There is no assumption of a regular path of projections between s and t.
The signed Morse chart supplied by stationary phase is compared with the
geometric Hessian by Sylvester's law. The coordinate change is constructed
from the chart differential, the physical split, and the spectral pivot.
-/

noncomputable section
namespace BerryTabor.Canonical.Maslov
open Matrix Stationary Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
variable {d : ℕ} {s t : ℝ} {q p : E d × E d → E d}
    {z : E d × E d → E d × E d} {y : E d × E d}

theorem mixed_signature {g : E (d+d) → ℝ} (c : Morse.Chart g)
    (hg : ContDiff ℝ ∞ g) (hz : fderiv ℝ g 0 = 0)
    (hi : InverseAt q p s z y) (hs : 0 < s) (ht : 0 < t) (hne : t-s ≠ 0)
    (h : ∀ x w, fderiv ℝ (fderiv ℝ g) 0 x w =
      2 * pair (PhaseBridge.block (PhaseBridge.tangent p z y) s t (Bilinear.split d x))
        (Bilinear.split d w)) :
    ∑ i, c.q i = signature (shearHessian (angularJac q (z y)) (angularJac p (z y)) s t) -
      d * inertia (t-s) := by
  let L := LinearMap.equivOfDetNeZero (fderiv ℝ c.e 0).toLinearMap (c.det_ne_zero c.center)
  let e := EuclideanSpace.equiv (Fin (d+d)) ℝ
  let D := (e.symm.toLinearEquiv.trans L).trans (Bilinear.split d).toLinearEquiv
  have hc : Lagrangian (angularJac q (z y)) (angularJac p (z y)) :=
    angular_lagrangian (ι := Fin d) hi.2.1.2.2
  have hh := hessian_symmetric hc (projection_regular hi) t
  let F := (pivot (t/(s-t)) hh).comp D.toLinearMap
  have hinj : Function.Injective F := (pivot_injective _ _).comp D.injective
  have he (v : Fin (d+d) → ℝ) :
      ∑ i, c.q i * v i ^ 2 = ∑ j, signs s t hh j * (F v j) ^ 2 := by
    let r := e.symm v
    have hu := PhaseBridge.second_in_chart c hg hz r r
    rw [PhaseBridge.form_second, h, ← PhaseBridge.form_inner] at hu
    have hu' := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hu
    exact hu'.trans (mixed_pivot hi hs ht hne hh (D v).1 (D v).2)
  have heq := inertia_compare c.q (signs s t hh) F (by simp) hinj he
  have hiq (i : Fin (d+d)) : inertia (c.q i) = c.q i := by
    rcases c.signs i with hq | hq <;> norm_num [inertia, hq]
  simp only [hiq, signs_sum hs ht hne hh, Fintype.card_fin] at heq
  exact heq

variable {a : E d × E d} (G : Generator q p a t) (H : Generator q p a s)

/-- The formula holds for every admissible local Morse chart in the
stationary phase expansion and every parameter near the source. -/
theorem signature_near (hs : ContDiff ℝ ∞ H.S) (hne : t-s ≠ 0) :
    ∀ᶠ u in 𝓝 (project q p t a), ∀ g : E (d+d) → ℝ, ContDiff ℝ ∞ g →
      (g =ᶠ[𝓝 0] fun y =>
        2 * PhaseBridge.transverse H.S s t u
          (PhaseBridge.center q p s (G.z u) + Bilinear.split d y)) →
      ∀ c : Morse.Chart g, ∑ i, c.q i =
        signature (shearHessian (angularJac q (G.z u)) (angularJac p (G.z u)) s t) -
          d * inertia (t-s) := by
  filter_upwards [PhaseBridge.section_data G H, PhaseBridge.center_critical G H]
    with u hu hc g hg he c
  let b := PhaseBridge.center q p s (G.z u)
  let r := (b.2,u.2)
  let T := PhaseBridge.transverse H.S s t u
  have ht : ContDiff ℝ ∞ T := PhaseBridge.smooth_at_parameter hs s t u
  have hd : ContDiff ℝ ∞ (fun x => 2 * T x) := contDiff_const.mul ht
  have hz : fderiv ℝ g 0 = 0 := by
    rw [PhaseBridge.shift_derivative (Bilinear.split d) (hd.differentiable (by simp) b) he,
      PhaseBridge.scaled_deriv ht, show fderiv ℝ T b = 0 from hc, smul_zero, ContinuousLinearMap.zero_comp]
  have hi : InverseAt q p s H.z r := hu.2.1.self_of_nhds.1
  have hh : H.z r = G.z u := hu.2.2
  rw [← hh]
  refine mixed_signature c hg hz hi H.pos G.pos hne ?_
  intro x w
  have hess : fderiv ℝ (fderiv ℝ T) b = pair.comp
      (PhaseBridge.block (PhaseBridge.tangent p H.z r) s t) :=
    PhaseBridge.hessian (u := u) (b := b) hu.2.1
  rw [PhaseBridge.shift_hessian (Bilinear.split d) hd he, PhaseBridge.second_scale ht, hess]
  rfl

end BerryTabor.Canonical.Maslov
