module

public import BerryTabor.TransverseTest
public import BerryTabor.PhaseBridgeRatio

@[expose] public section


/-!
# Two directional derivative identities for the mixed Hessian

The vertical derivative gives the lower row, and the horizontal
derivative restricted to the graph gives the remaining diagonal block.
The top left block of the original Hessian need never be evaluated.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pair_representation [FiniteDimensional ℝ V]
    (D : V × V →L[ℝ] V × V →L[ℝ] ℝ) :
    ∃ A : V × V →L[ℝ] V × V, D = pair.comp A := by
  let W := V × V
  have hd : Module.finrank ℝ W = Module.finrank ℝ (W →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hi : Function.Injective (pair (V := V)).toLinearMap :=
    (injective_iff_map_eq_zero _).mpr fun _ => PhaseBridge.pair_zero.mp
  have hb : Function.Bijective (pair (V := V)).toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let L := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  refine ⟨L.symm.toContinuousLinearMap.comp D,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  exact (L.apply_symm_apply (D x)).symm

variable {Φ : V × V → ℝ} {Q Y f : V → V} {w y : V} {s t : ℝ}
    {A : V × V →L[ℝ] V × V}
    (hΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (Q w,w))
    (hQ : DifferentiableAt ℝ Q w)
    (hA : fderiv ℝ (fderiv ℝ Φ) (Q w,w) = pair.comp A)

include hΦ hQ hA in
theorem lower_row (hf : DifferentiableAt ℝ f (Q w))
    (v : ∀ᶠ b : V × V in 𝓝 (Q w,w), ∀ r,
      fderiv ℝ Φ b (0,r) = s⁻¹ * ⟪f b.1 - f (Q b.2),r⟫)
    (a b : V) :
    (A (a,b)).2 = s⁻¹ • (fderiv ℝ f (Q w) a - fderiv ℝ f (Q w) (fderiv ℝ Q w b)) := by
  apply ext_inner_right ℝ
  intro r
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
    s⁻¹ * (⟪f (Q w) - f (Q w),0⟫ +
      ⟪fderiv ℝ f (Q w) a - fderiv ℝ f (Q w) (fderiv ℝ Q w b),r⟫) at hh
  rw [hA,ContinuousLinearMap.comp_apply,pair_apply,map_zero,zero_add,inner_zero_right,zero_add,
    inner_zero_right,zero_add] at hh
  rw [real_inner_smul_left]
  exact hh

include hΦ hQ hA in
theorem graph_row (hY : DifferentiableAt ℝ Y w)
    (u : ∀ᶠ b in 𝓝 w, ∀ r,
      fderiv ℝ Φ (Q b,b) (r,0) = t⁻¹ * ⟪Y b - y,r⟫) (b : V) :
    (A (fderiv ℝ Q w b,b)).1 = t⁻¹ • fderiv ℝ Y w b := by
  apply ext_inner_right ℝ
  intro r
  have hq := hQ.hasFDerivAt.prodMk (hasFDerivAt_id w)
  have hd := (HasFDerivAt.comp (f := fun x => (Q x,x)) (g := fderiv ℝ Φ)
    (G := V × V →L[ℝ] ℝ) w hΦ.hasFDerivAt hq).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (r,(0:V)) w)
  have he := ((hY.hasFDerivAt.sub_const y).inner ℝ
    (hasFDerivAt_const (𝕜 := ℝ) r w)).const_mul t⁻¹
  have hg := hd.unique (he.congr_of_eventuallyEq (u.mono fun _ hu => hu r))
  have hh := DFunLike.congr_fun hg b
  change (fderiv ℝ Φ (Q w,w)) 0 +
    fderiv ℝ (fderiv ℝ Φ) (Q w,w) (fderiv ℝ Q w b,b) (r,0) =
    t⁻¹ * (⟪Y w - y,0⟫ + ⟪fderiv ℝ Y w b,r⟫) at hh
  rw [hA,ContinuousLinearMap.comp_apply,pair_apply,map_zero,zero_add,inner_zero_right,add_zero,
    inner_zero_right,zero_add] at hh
  rw [real_inner_smul_left]
  exact hh

end BerryTabor.Canonical.Transport
