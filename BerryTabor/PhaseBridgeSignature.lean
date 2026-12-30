module

public import BerryTabor.PhaseBridgeAmplitude
public import BerryTabor.PhaseBridgePlanes
public import BerryTabor.PhaseBridgePath
public import BerryTabor.PhaseBridgeCount

@[expose] public section


/-! # Exact cancellation of the signature along a regular shear path -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {s t : ℝ}

theorem split_signature {f : E (d+d) → ℝ} (c : Morse.Chart f)
    (hf : ContDiff ℝ ∞ f) (hz : fderiv ℝ f 0 = 0)
    (P : E d →L[ℝ] E d) (hs : 0 < s) (ht : 0 < t)
    (hp : ∀ v, 0 ≤ ⟪transition P s t v,v⟫)
    (h : ∀ x y, fderiv ℝ (fderiv ℝ f) 0 x y =
      2 * pair (block P s t (Bilinear.split d x)) (Bilinear.split d y)) :
    ∀ h : ℝ, 0 < h → prefactor (width c.q h) = (h:ℂ)^d := by
  let T := LinearMap.equivOfDetNeZero (fderiv ℝ c.e 0).toLinearMap (c.det_ne_zero c.center)
  let L := T.trans (Bilinear.split d).toLinearEquiv
  have he (v : E (d+d)) : Stationary.form c.q v = quad P s t (L v) := by
    have hh := second_in_chart c hf hz v v
    rw [form_second,h,← form_inner] at hh
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hh
  obtain ⟨B,C,hb,hc,hB,hC⟩ := planes P hs ht hp
  have hp' (x : E d) : 0 ≤ Stationary.form c.q (L.symm (B x)) := by
    rw [he,L.apply_symm_apply]
    exact hB x
  have hn' (x : E d) : Stationary.form c.q (L.symm (C x)) ≤ 0 := by
    rw [he,L.apply_symm_apply]
    exact hC x
  obtain ⟨hpos,hneg⟩ := balanced c.signs (L.symm.toLinearMap.comp B) (L.symm.toLinearMap.comp C)
    (L.symm.injective.comp hb) (L.symm.injective.comp hc) hp' hn'
  exact fun _ hh => paired_roots c.signs hpos hneg hh

variable {q p : E d × E d → E d} {a : E d × E d}
    (G : Generator q p a t) (H : Generator q p a s)

theorem signature_at (hs : ContDiff ℝ ∞ H.S) (g : E (d+d) → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : g =ᶠ[𝓝 0] fun y => recentered G H (Bilinear.split d) (0,y))
    (c : Morse.Chart g) (hp : RegularPath q p a s t) :
    ∀ h : ℝ, 0 < h → prefactor (width c.q h) = (h:ℂ)^d := by
  let u := project q p t a
  let b := center q p s (G.z u)
  let r := (b.2,u.2)
  let P := tangent p H.z r
  let T := transverse H.S s t u
  have hu := (section_data G H).self_of_nhds
  have hr : H.z r = a := hu.2.2.trans G.source.self_of_nhds
  have ht : ContDiff ℝ ∞ T := smooth_at_parameter hs s t u
  have hd : ContDiff ℝ ∞ (fun x => 2 * T x) := contDiff_const.mul ht
  have he' : g =ᶠ[𝓝 0] (fun y => 2 * T (b + Bilinear.split d y)) := by
    simpa only [recentered,add_zero] using he
  have hz : fderiv ℝ g 0 = 0 := by
    rw [shift_derivative (Bilinear.split d) (hd.differentiable (by simp) b) he',
      scaled_deriv ht, show fderiv ℝ T b = 0 from (center_critical G H).self_of_nhds,
      smul_zero,ContinuousLinearMap.zero_comp]
  have hw : ∀ v, 0 ≤ ⟪transition P s t v,v⟫ := by
    have hr' : RegularPath q p (H.z r) s t := hr.symm ▸ hp
    exact transition_nonnegative hu.2.1.self_of_nhds.1 hr'
  refine split_signature c hg hz P H.pos G.pos hw ?_
  intro x y
  have hess : fderiv ℝ (fderiv ℝ T) b = pair.comp (block P s t) :=
    hessian (u := u) (b := b) hu.2.1
  rw [shift_hessian (Bilinear.split d) hd he',second_scale ht,hess]
  rfl

end BerryTabor.Canonical.PhaseBridge
