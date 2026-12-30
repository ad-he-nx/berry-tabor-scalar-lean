module

public import BerryTabor.ChangeDensityBlock
public import BerryTabor.ChangeDensityProjection
public import BerryTabor.TransverseCenter

@[expose] public section


/-!
# Jacobians at the common critical section

The configuration coordinate change contributes its own determinant.
No inverse to either original position projection is used.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (jac)
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q p Q P : V × V → V} {s t : ℝ} {a : V × V}
    {z g : V × V → V × V} {I w y : V} {S : V × V → ℝ} {F : V → V}

theorem joint_density (hf : ContDiff ℝ ∞ F) (hS : ContDiff ℝ ∞ S)
    (hs : 0 < s) (ht : 0 < t)
    (h : ∀ᶠ u in 𝓝 (w,I), GeneratedAt Q P s z S u)
    (k : InverseAt q p t g (y,I)) (he : z (w,I) = g (y,I))
    (hr : ∀ᶠ r in 𝓝 (z (w,I)), Related q p Q P F r)
    (A : V × V →L[ℝ] V × V)
    (hA : fderiv ℝ (fderiv ℝ (jointPhase F S s t y I)) (q (z (w,I)),w) = pair.comp A) :
    (s*t)^Module.finrank ℝ V * |A.det| * |(jac Q P s (z (w,I))).det| =
      |(fderiv ℝ F (q (z (w,I)))).det| * |(jac q p t (z (w,I))).det| := by
  let R (v : V) := q (z (v,I))
  have hg := h.self_of_nhds
  have hd := k.2.1.1
  rw [← he] at hd
  have hz := hg.1.1
  have hR : DifferentiableAt ℝ R w :=
    (hd.differentiableAt (by simp)).comp w ((hz.differentiableAt (by simp)).comp w
      (differentiableAt_id.prodMk (differentiableAt_const I)))
  have hY := (readMixed_regular hg.1 k he).1
  have hc : ContinuousAt (fun v => (v,I)) w := continuousAt_id.prodMk_nhds continuousAt_const
  have aux := hc.eventually (h.and (hz.continuousAt.eventually hr))
  have hv : ∀ᶠ b : V × V in 𝓝 (R w,w), ∀ r,
      fderiv ℝ (jointPhase F S s t y I) b (0,r) = s⁻¹ * ⟪F b.1 - F (R b.2),r⟫ := by
    filter_upwards [continuousAt_snd.eventually aux] with b hb r
    exact vertical hf hb.1 hs.ne' hb.2 t _ y r
  have hu : ∀ᶠ b in 𝓝 w, ∀ r, fderiv ℝ (jointPhase F S s t y I) (R b,b) (r,0) =
      t⁻¹ * ⟪readMixed q p t z I b - y,r⟫ := by
    filter_upwards [aux] with b hb r
    exact horizontal hf hb.1 hs.ne' ht.ne' hb.2 y r
  have hdet := hessian_det hs ht
    (((joint_smooth hf hS s t y I).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
    (hf.differentiable (by simp) _) hR hY hv hu A hA
  rw [hdet,mul_assoc,← abs_mul,readMixed_det hg.1 k he]

variable (G : Generator q p a t) (H : Generator Q P a s)

theorem density_section (hf : Change q p Q P a F) (hs : ContDiff ℝ ∞ H.S) :
    ∀ᶠ u in 𝓝 (project q p t a), ∀ A : V × V →L[ℝ] V × V,
      fderiv ℝ (fderiv ℝ (transverse F H.S s t u)) (center q Q P s (G.z u)) = pair.comp A →
      (s*t)^Module.finrank ℝ V * |A.det| * |(jac Q P s (G.z u)).det| =
        |(fderiv ℝ F (q (G.z u))).det| * |(jac q p t (G.z u)).det| := by
  have hc := G.target.self_of_nhds.1.1.continuousAt.tendsto
  rw [G.source.self_of_nhds] at hc
  have hp := H.target.self_of_nhds.1.2.1
  rw [H.source.self_of_nhds] at hp
  have he := ((hp.derivative s).continuousAt.tendsto.comp hc).eventually
    (eventually_eventually_nhds.mpr H.target)
  filter_upwards [G.target,hc.eventually H.source,he,
    hc.eventually (eventually_eventually_nhds.mpr hf.lifted)] with u hu hz hw hr A hA
  have hj : (G.z u).2 = u.2 := (congrArg Prod.snd hu.1.2.2.1 : (project q p t (G.z u)).2 = _)
  let w := (center q Q P s (G.z u)).2
  have heq : (w,u.2) = project Q P s (G.z u) := Prod.ext rfl hj.symm
  rw [Function.comp_apply] at hw
  rw [← heq] at hw hz
  have ht := joint_density hf.smooth hs H.pos G.pos hw hu.1 hz
    (by rw [hz]; exact hr) A (by rw [hz]; exact hA)
  rw [hz] at ht
  exact ht

end BerryTabor.Canonical.Transport
