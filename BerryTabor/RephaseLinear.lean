module

public import BerryTabor.RephaseTransition
public import BerryTabor.TorusTransition

@[expose] public section


/-! # The angular derivative of a change preserving the action leaves -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary TorusTransition
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {a s t : E d} {f : E d → E d} {g k : E d × E d → E d}

def angularBlock (g : E d × E d → E d) (t a : E d) :=
  (fderiv ℝ g (t,a)).comp (ContinuousLinearMap.inl ℝ (E d) (E d))

theorem lifted_base (h : CanonicalAt g (f ∘ Prod.snd) (t,a)) :
    ContDiffAt ℝ ∞ f a :=
  h.2.1.comp a (contDiffAt_const (c := t) |>.prodMk contDiffAt_id)

theorem angular_derivative (h : CanonicalAt g (f ∘ Prod.snd) (t,a)) :
    HasFDerivAt (fun u => g (u,a)) (angularBlock g t a) t :=
  ((h.1.differentiableAt (by simp)).hasFDerivAt).comp t (hasFDerivAt_prodMk_left t a)

theorem angular_mixed (h : CanonicalAt g (f ∘ Prod.snd) (t,a)) :
    Mixed (fderiv ℝ f a) (angularBlock g t a) := by
  refine ⟨(angularBlock g t a).differentiable,fun z u v => ?_⟩
  have he := h.2.2 (0,u) (v,0)
  rw [fderiv_comp _ ((lifted_base h).differentiableAt (by simp)) differentiableAt_snd,
    hasFDerivAt_snd.fderiv] at he
  rw [((angularBlock g t a).hasFDerivAt (x := z)).fderiv]
  change ⟪fderiv ℝ f a u,fderiv ℝ g (t,a) (v,0)⟫ = _
  change ⟪fderiv ℝ g (t,a) (0,u),fderiv ℝ f a 0⟫ -
    ⟪fderiv ℝ f a u,fderiv ℝ g (t,a) (v,0)⟫ = ⟪(0 : E d),0⟫ - ⟪u,v⟫ at he
  simpa only [map_zero,
    inner_zero_right,inner_zero_left,zero_sub,neg_inj] using he

theorem angular_unique (h : CanonicalAt g (f ∘ Prod.snd) (t,a))
    (h' : CanonicalAt k (f ∘ Prod.snd) (s,a)) :
    angularBlock g t a = angularBlock k s a := by
  have hh := angular_mixed h
  have hh' := angular_mixed h'
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,hu⟩ := hh.bijective.2 (angularBlock g t a v - angularBlock k s a v)
  have he : ⟪fderiv ℝ f a u,angularBlock g t a v - angularBlock k s a v⟫ = 0 := by
    simpa only [map_zero,sub_zero,inner_sub_right] using
      sub_eq_zero.mpr ((hh.pair u v).trans (hh'.pair u v).symm)
  rw [hu] at he
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

end BerryTabor.Canonical.Transport.Rephase
