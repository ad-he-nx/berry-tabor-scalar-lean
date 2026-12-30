module

public import BerryTabor.ChangeDensityFactors

@[expose] public section


/-! # Smoothness of the density correction on regular mixed patches -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff ComplexConjugate
open PhaseBridge (jac)
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a x : E d × E d}
    {F : E d → E d}

theorem mixed_axis_det (q p : E d × E d → E d) (t : ℝ) (x : E d × E d) :
    (jac q p t x).det = (Inertia.axisAt q p t x).det := by
  let B := (ContinuousLinearMap.fst ℝ (E d) (E d)).comp ((jac q p t x).comp
    (ContinuousLinearMap.inr ℝ (E d) (E d)))
  let I := ContinuousLinearMap.id ℝ (E d)
  have hl (v : E d) : jac q p t x (v,0) = (Inertia.axisAt q p t x v,0) := rfl
  have hr (v : E d) : jac q p t x (0,v) = (B v,I v) := rfl
  have hi : I.det = 1 := LinearMap.det_id
  rw [PhaseBridge.det_triangular _ _ _ _ hl hr,hi,mul_one]

theorem invertible_det {A : E d →L[ℝ] E d} (hi : Function.Injective A) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mp
    ((Module.End.isUnit_iff _).mpr ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩))

theorem halfFactor_smooth (G : Generator q p a t) :
    ContDiffAt ℝ ∞ (halfFactor q p t) a := by
  have hc := Inertia.canonical G
  have hA : ContDiffAt ℝ ∞ (Inertia.axisAt q p t) a :=
    ((hc.1.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).add
      (((hc.2.1.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).const_smul t)
  have hn := invertible_det (Inertia.axis_injective G)
  have hp := mul_pos (pow_pos G.pos d) (abs_pos.mpr hn)
  have hu := (Morse.det_smooth.contDiffAt.comp a hA).abs hn
  unfold halfFactor
  simp only [mixed_axis_det]
  exact ((contDiffAt_const.mul hu).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'

theorem densityFactor_smooth (G : Generator q p a t) (H : Generator Q P a s)
    (hf : Change q p Q P a F) : ContDiffAt ℝ ∞ (densityFactor q p Q P F s t) a := by
  have hi := invertible_det hf.regular.self_of_nhds
  have hd := (hf.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt.comp a
    (Inertia.canonical G).1
  have hu := (Morse.det_smooth.contDiffAt.comp a hd).abs hi
  exact (((hu.sqrt (abs_ne_zero.mpr hi)).mul (halfFactor_smooth G)).mul (halfFactor_smooth H))

theorem densityFactor_near (G : Generator q p a t) (H : Generator Q P a s)
    (hf : Change q p Q P a F) :
    ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ (densityFactor q p Q P F s t) x := by
  filter_upwards [Inertia.recenter_near G,Inertia.recenter_near H,Inertia.change_near hf]
    with x h₁ h₂ h₃
  exact densityFactor_smooth h₁.choose h₂.choose h₃

end BerryTabor.Canonical.Transport
