module

public import BerryTabor.PhaseBridge

@[expose] public section


/-!
# Nondegeneracy of the transverse Hessian for mixed canonical columns

The bottom block of the Hessian equation identifies the physical
displacement. The top block then puts the underlying displacement in
the kernel of the first mixed projection. No assumption on Hessians,
signature, or the absence of caustics is used.
-/

noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def block (P : V →L[ℝ] V) (s t : ℝ) : V × V →L[ℝ] V × V :=
  let X := ContinuousLinearMap.fst ℝ V V
  let Z := ContinuousLinearMap.snd ℝ V V
  let D := s⁻¹ • (Z - X)
  (D - t⁻¹ • (0 - X)).prod (P.comp Z - D)

def tangent (p : V × V → V) (z : V × V → V × V) (w : V × V) : V →L[ℝ] V :=
  (fderiv ℝ p (z w)).comp ((fderiv ℝ z w).comp (ContinuousLinearMap.inl ℝ V V))

variable {q p : V × V → V} {s t : ℝ} {S : V × V → ℝ}
    {z g : V × V → V × V} {u b r : V × V}

theorem slope_deriv (h : InverseAt q p s z (b.2,u.2)) :
    HasFDerivAt (slope p z s t u) (block (tangent p z (b.2,u.2)) s t) b := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := b)
  have hw := hasFDerivAt_snd (𝕜 := ℝ) (p := b)
  have hy := hasFDerivAt_const u.1 b (𝕜 := ℝ)
  let i (x : V × V) := (x.2,u.2)
  have hi := hw.prodMk (hasFDerivAt_const u.2 b)
  have hz := HasFDerivAt.comp (f := i) b (h.1.differentiableAt (by simp)).hasFDerivAt hi
  have hp := HasFDerivAt.comp (f := z ∘ i) b (h.2.1.2.1.differentiableAt (by simp)).hasFDerivAt hz
  have hm := (hw.sub hx).const_smul s⁻¹
  exact (hm.sub ((hy.sub hx).const_smul t⁻¹)).prodMk (hp.sub hm)

theorem hessian (h : ∀ᶠ w in 𝓝 (b.2,u.2), GeneratedAt q p s z S w) :
    fderiv ℝ (fderiv ℝ (transverse S s t u)) b =
      pair.comp (block (tangent p z (b.2,u.2)) s t) := by
  have hd := slope_deriv (t := t) (u := u) (b := b) h.self_of_nhds.1
  have hpair := (pair (V := V)).hasFDerivAt (x := slope p z s t u b)
  have hi : ContinuousAt (fun v : V × V => (v.2,u.2)) b :=
    continuousAt_snd.prodMk_nhds continuousAt_const
  refine ((HasFDerivAt.comp (G := V × V →L[ℝ] ℝ) b hpair hd).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [hi.eventually h] with v hv
  exact derivative (u := u) (b := v) hv

variable [FiniteDimensional ℝ V]

theorem mixed_injective (h : InverseAt q p t g u) :
    Function.Injective (mixed (fderiv ℝ q (g u)) (fderiv ℝ p (g u)) t) := by
  apply (LinearMap.injective_iff_surjective (f :=
    (mixed (fderiv ℝ q (g u)) (fderiv ℝ p (g u)) t).toLinearMap)).mpr
  exact fun v => ⟨fderiv ℝ g u v,h.2.2.2 v⟩

theorem block_injective (hs : s ≠ 0) (ht : t ≠ 0)
    (h : InverseAt q p s z r) (k : InverseAt q p t g u) (hk : z r = g u) :
    Function.Injective (block (tangent p z r) s t) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,w⟩ hw
  let v := fderiv ℝ z r (w,0)
  let a := fderiv ℝ q (z r) v
  let p' := fderiv ℝ p (z r) v
  have hh : (a + s • p',v.2) = (w,0) := h.2.2.2 (w,0)
  have ha : a + s • p' = w := congrArg Prod.fst hh
  have h₁ : s⁻¹ • (w-x) - t⁻¹ • ((0 : V)-x) = 0 := congrArg Prod.fst hw
  have h₂ : p' - s⁻¹ • (w-x) = 0 := congrArg Prod.snd hw
  have hx : x = a := by
    have he := congrArg (s • ·) (sub_eq_zero.mp h₂)
    rw [smul_inv_smul₀ hs,← ha] at he
    exact add_left_cancel ((sub_eq_iff_eq_add.mp he.symm).symm.trans (add_comm _ _))
  have hz : a + t • p' = 0 := by
    have he := congrArg (t • ·) ((sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₁))
    rw [smul_inv_smul₀ ht,hx] at he
    rw [he]; abel
  have hv : v = 0 := by
    apply mixed_injective k
    rw [map_zero,← hk]
    exact Prod.ext hz (congrArg Prod.snd hh : (a+s • p',v.2).2 = _)
  have hq : a = 0 := by unfold a; rw [hv,map_zero]
  have hp : p' = 0 := by unfold p'; rw [hv,map_zero]
  rw [hx,← ha,hq,hp,smul_zero,add_zero]
  rfl

theorem half_equiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (D : W →L[ℝ] W →L[ℝ] ℝ) (hi : Function.Injective D) :
    ∃ H : W ≃L[ℝ] (W →L[ℝ] ℝ), H.toContinuousLinearMap = (1/2 : ℝ) • D := by
  let M := ((1/2 : ℝ) • D).toLinearMap
  have hm : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    change (1/2 : ℝ) • D w = 0 at hw
    exact hi (((smul_eq_zero.mp hw).resolve_left (by norm_num)).trans (map_zero D).symm)
  have hd : Module.finrank ℝ W = Module.finrank ℝ (W →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hb : Function.Bijective M :=
    ⟨hm,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hm⟩
  exact ⟨(LinearEquiv.ofBijective M hb).toContinuousLinearEquiv,rfl⟩

/-- The factor 1/2 is the normalization used by the parametric Morse lemma. -/
theorem transverse_nonzero (hs : s ≠ 0) (ht : t ≠ 0)
    (h : ∀ᶠ w in 𝓝 (b.2,u.2), GeneratedAt q p s z S w)
    (k : InverseAt q p t g u) (hk : z (b.2,u.2) = g u) :
    ∃ H : (V × V) ≃L[ℝ] ((V × V) →L[ℝ] ℝ),
      H.toContinuousLinearMap =
        (1/2 : ℝ) • fderiv ℝ (fderiv ℝ (transverse S s t u)) b := by
  apply half_equiv
  rw [hessian h]
  have hp : Function.Injective (pair (V := V)) :=
    (injective_iff_map_eq_zero _).mpr fun _ => pair_zero.mp
  exact hp.comp (block_injective hs ht h.self_of_nhds.1 k hk)

end BerryTabor.Canonical.PhaseBridge
