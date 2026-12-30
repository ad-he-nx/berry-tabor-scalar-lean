module

public import BerryTabor.TransverseChange
public import BerryTabor.TransverseTest

@[expose] public section


/-! # Nonlinear mixed products at the common canonical point

In two unrelated shears the vertical equation fixes the configuration
coordinate.  The horizontal equation fixes the first mixed position.
Neither of the unmodified configuration projections is inverted.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p Q P : V × V → V} {s t : ℝ} {a : V × V} {f : V → V}
    {z g : V × V → V × V} {S : V × V → ℝ} {y I x w : V}


def readMixed (q p : V × V → V) (t : ℝ) (z : V × V → V × V) (I w : V) :=
  (project q p t (z (w,I))).1

variable [FiniteDimensional ℝ V]

theorem readMixed_regular (h : InverseAt Q P s z (w,I))
    (k : InverseAt q p t g (y,I)) (he : z (w,I) = g (y,I)) :
    DifferentiableAt ℝ (readMixed q p t z I) w ∧
    Function.Injective (fderiv ℝ (readMixed q p t z I) w) := by
  have ha := k.2.1.derivative t
  rw [← he] at ha
  have hi := (hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_const I w)
  have hz := (h.1.differentiableAt (by simp)).hasFDerivAt.comp w hi
  have hd := (ha.comp w hz).fst
  refine ⟨hd.differentiableAt,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  rw [show fderiv ℝ (readMixed q p t z I) w = _ from hd.fderiv] at hb
  let v := fderiv ℝ z (w,I) (b,0)
  have h0 := h.2.2.2 (b,0)
  have hs : v.2 = 0 := congrArg Prod.snd h0
  have hu : v = 0 := by
    apply PhaseBridge.mixed_injective k
    rw [map_zero,← he]
    exact Prod.ext hb hs
  have heq : (b,(0:V)) = (0,0) := by
    rw [← h0]
    change mixed _ _ s v = 0
    rw [hu,map_zero]
  exact congrArg Prod.fst heq

theorem joint_regular (hf : ContDiff ℝ ∞ f) (hS : ContDiff ℝ ∞ S)
    (hs : s ≠ 0) (ht : t ≠ 0)
    (h : ∀ᶠ u in 𝓝 (w,I), GeneratedAt Q P s z S u)
    (k : InverseAt q p t g (y,I)) (he : z (w,I) = g (y,I))
    (hr : ∀ᶠ r in 𝓝 (z (w,I)), Related q p Q P f r)
    (hi : Function.Injective (fderiv ℝ f (q (z (w,I))))) :
    fderiv ℝ (jointPhase f S s t y I) (q (z (w,I)),w) = 0 ∧
    ∃ H : (V × V) ≃L[ℝ] ((V × V) →L[ℝ] ℝ), H.toContinuousLinearMap =
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ (jointPhase f S s t y I)) (q (z (w,I)),w) := by
  let R (v : V) := q (z (v,I))
  have hg := h.self_of_nhds
  have hd := k.2.1.1
  rw [← he] at hd
  have hz := hg.1.1
  have hy : project q p t (z (w,I)) = (y,I) := he ▸ k.2.2.1
  have hR : DifferentiableAt ℝ R w :=
    (hd.differentiableAt (by simp)).comp w ((hz.differentiableAt (by simp)).comp w
      (differentiableAt_id.prodMk (differentiableAt_const I)))
  obtain ⟨hY,inj⟩ := readMixed_regular hg.1 k he
  have hc : ContinuousAt (fun v => (v,I)) w := continuousAt_id.prodMk_nhds continuousAt_const
  have aux := hc.eventually (h.and (hz.continuousAt.eventually hr))
  have hv : ∀ᶠ b : V × V in 𝓝 (R w,w), ∀ r,
      fderiv ℝ (jointPhase f S s t y I) b (0,r) = s⁻¹ * ⟪f b.1 - f (R b.2),r⟫ := by
    filter_upwards [continuousAt_snd.eventually aux] with b hb r
    exact vertical hf hb.1 hs hb.2 t _ y r
  have hu : ∀ᶠ b in 𝓝 w, ∀ r, fderiv ℝ (jointPhase f S s t y I) (R b,b) (r,0) =
      t⁻¹ * ⟪readMixed q p t z I b - y,r⟫ := by
    filter_upwards [aux] with b hb r
    exact horizontal hf hb.1 hs ht hb.2 y r
  constructor
  · apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    have hu' := hu.self_of_nhds u
    have hv' := hv.self_of_nhds v
    simp only [readMixed,hy,sub_self,inner_zero_left,mul_zero] at hu' hv'
    rw [show (u,v) = (u,(0:V)) + (0,v) by simp,map_add,hu',hv',zero_add,zero_apply]
  apply PhaseBridge.half_equiv
  exact test_hessian hs ht
    (((joint_smooth hf hS s t y I).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
    (hf.differentiable (by simp) _) hR hY hi inj hv hu
end BerryTabor.Canonical.Transport
