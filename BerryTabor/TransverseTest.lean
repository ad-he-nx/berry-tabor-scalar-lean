module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section


/-! # A two-step test for a transverse Hessian

The vertical derivative first forces a null vector to be tangent to the
graph of Q. Along that graph the horizontal derivative recovers the first
mixed coordinate. This avoids differentiating any chart Jacobian twice.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem test_hessian {Φ : V × V → ℝ} {Q Y f : V → V} {w y : V} {s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0)
    (hΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (Q w,w))
    (hf : DifferentiableAt ℝ f (Q w)) (hQ : DifferentiableAt ℝ Q w)
    (hY : DifferentiableAt ℝ Y w)
    (fi : Function.Injective (fderiv ℝ f (Q w))) (yi : Function.Injective (fderiv ℝ Y w))
    (v : ∀ᶠ b : V × V in 𝓝 (Q w,w), ∀ r,
      fderiv ℝ Φ b (0,r) = s⁻¹ * ⟪f b.1 - f (Q b.2),r⟫)
    (u : ∀ᶠ b in 𝓝 w, ∀ r,
      fderiv ℝ Φ (Q b,b) (r,0) = t⁻¹ * ⟪Y b - y,r⟫) :
    Function.Injective (fderiv ℝ (fderiv ℝ Φ) (Q w,w)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ h
  have ha : a = fderiv ℝ Q w b := by
    apply fi
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    let r := fderiv ℝ f (Q w) a - fderiv ℝ f (Q w) (fderiv ℝ Q w b)
    have hd := hΦ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0:V),r) (Q w,w))
    have h₁ := hf.hasFDerivAt.comp (Q w,w)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (Q w,w)))
    have h₂ := (hf.hasFDerivAt.comp w hQ.hasFDerivAt).comp (Q w,w)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (Q w,w)))
    have he := ((h₁.sub h₂).inner ℝ
      (hasFDerivAt_const (𝕜 := ℝ) r (Q w,w))).const_mul s⁻¹
    have hg := hd.unique (he.congr_of_eventuallyEq (v.mono fun _ hv => hv r))
    have hh := DFunLike.congr_fun hg (a,b)
    change (fderiv ℝ Φ (Q w,w)) 0 + fderiv ℝ (fderiv ℝ Φ) (Q w,w) (a,b) (0,r) =
      s⁻¹ * (⟪f (Q w) - f (Q w),0⟫ + ⟪r,r⟫) at hh
    rw [h,map_zero,zero_apply,zero_add,inner_zero_right,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (inv_ne_zero hs)
  have hb : b = 0 := by
    apply yi
    rw [map_zero]
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    let r := fderiv ℝ Y w b
    have hq := hQ.hasFDerivAt.prodMk (hasFDerivAt_id w)
    have hd := (HasFDerivAt.comp (f := fun x => (Q x,x)) (g := fderiv ℝ Φ) (G := V × V →L[ℝ] ℝ) w hΦ.hasFDerivAt hq).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (r,(0:V)) w)
    have he := ((hY.hasFDerivAt.sub_const y).inner ℝ
      (hasFDerivAt_const (𝕜 := ℝ) r w)).const_mul t⁻¹
    have hg := hd.unique (he.congr_of_eventuallyEq (u.mono fun _ hu => hu r))
    have hh := DFunLike.congr_fun hg b
    change (fderiv ℝ Φ (Q w,w)) 0 +
      fderiv ℝ (fderiv ℝ Φ) (Q w,w) (fderiv ℝ Q w b,b) (r,0) =
      t⁻¹ * (⟪Y w - y,0⟫ + ⟪r,r⟫) at hh
    rw [← ha,h,map_zero,zero_apply,zero_add,inner_zero_right,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (inv_ne_zero ht)
  rw [ha,hb,map_zero]
  rfl

end BerryTabor.Canonical.Transport
