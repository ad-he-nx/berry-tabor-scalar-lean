module

public import BerryTabor.PhaseBridgeRecenter

@[expose] public section


/-!
# Changing the angular lift of the second generating function

The two coordinate representatives need agree only as germs after a
translation in the first component. Both the generating differential
and the inverse identities are transported.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Match (q p q' p' : V × V → V) (x : V × V) (δ : V) : Prop where
  position : q =ᶠ[𝓝 x] fun a => q' (a + (δ,0))
  momentum : p =ᶠ[𝓝 x] fun a => p' (a + (δ,0))

variable {q p q' p' : V × V → V} {s : ℝ} {a x y : V × V}
    {δ : V} {z : V × V → V × V} {S : V × V → ℝ}

omit [InnerProductSpace ℝ V] in
theorem Match.near (h : Match q p q' p' x δ) :
    ∀ᶠ v in 𝓝 x, Match q p q' p' v δ := by
  filter_upwards [h.position.eventuallyEq_nhds,h.momentum.eventuallyEq_nhds] with v hv hw
  exact ⟨hv,hw⟩

theorem Match.projects (h : Match q p q' p' x δ) (s : ℝ) :
    project q p s x = project q' p' s (x+(δ,0)) := by
  simp only [project,h.position.eq_of_nhds,h.momentum.eq_of_nhds,Prod.snd_add,add_zero]

theorem Match.canonical (h : Match q p q' p' x δ) (hc : CanonicalAt q' p' (x+(δ,0))) :
    CanonicalAt q p x := by
  have hi : ContDiffAt ℝ ∞ (fun w : V × V => w+(δ,0)) x := contDiffAt_id.add contDiffAt_const
  have hq := h.position.fderiv_eq (𝕜 := ℝ)
  have hp := h.momentum.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hq hp
  refine ⟨(hc.1.comp (f := fun w => w+(δ,0)) x hi).congr_of_eventuallyEq h.position,
    (hc.2.1.comp (f := fun w => w+(δ,0)) x hi).congr_of_eventuallyEq h.momentum,?_⟩
  rw [hq,hp]
  exact hc.2.2

def back (z : V × V → V × V) (δ : V) (y : V × V) := z y - (δ,0)
def adjusted (S : V × V → ℝ) (δ : V) (k : ℝ) (y : V × V) := S y - (⟪y.2,δ⟫ + k)

theorem lift_inverse (hi : InverseAt q' p' s z y) (h : Match q p q' p' (back z δ y) δ) :
    InverseAt q p s (back z δ) y := by
  have he : back z δ y + (δ,0) = z y := sub_add_cancel _ _
  have hc : CanonicalAt q' p' (back z δ y + (δ,0)) := by rw [he]; exact hi.2.1
  refine ⟨hi.1.sub contDiffAt_const,h.canonical hc,?_,?_⟩
  · rw [h.projects,he]
    exact hi.2.2.1
  have hq := h.position.fderiv_eq (𝕜 := ℝ)
  have hp := h.momentum.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right,he] at hq hp
  have hz : fderiv ℝ (back z δ) y = fderiv ℝ z y :=
    ((hi.1.differentiableAt (by simp)).hasFDerivAt.sub_const (δ,(0:V))).fderiv
  rw [hq,hp,hz]
  exact hi.2.2.2

theorem lift_generated (hg : GeneratedAt q' p' s z S y)
    (h : Match q p q' p' (back z δ y) δ) (k : ℝ) :
    GeneratedAt q p s (back z δ) (adjusted S δ k) y := by
  have he : back z δ y + (δ,0) = z y := sub_add_cancel _ _
  have hp := h.momentum.eq_of_nhds
  rw [he] at hp
  refine ⟨lift_inverse hg.1 h,hg.2.1.sub
    ((contDiffAt_snd.inner ℝ contDiffAt_const).add contDiffAt_const),?_⟩
  have hm := (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).inner ℝ (hasFDerivAt_const δ y)
  have hd := hg.2.2.sub (hm.add_const k)
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change ⟪p' (z y),v.1⟫ + ⟪(z y).1,v.2⟫ -
    (⟪y.2,(0:V)⟫ + ⟪v.2,δ⟫) = ⟪p (back z δ y),v.1⟫ + ⟪(z y).1-δ,v.2⟫
  rw [hp,inner_zero_right,zero_add,inner_sub_left,real_inner_comm δ v.2]
  ring

def liftGenerator (H : Generator q' p' (x+(δ,0)) s) (h : Match q p q' p' x δ) (k : ℝ) :
    Generator q p x s where
  pos := H.pos
  z := back H.z δ
  S := adjusted H.S δ k
  source := by
    have hc : Tendsto (fun w => w + (δ,(0:V))) (𝓝 x) (𝓝 (x+(δ,0))) :=
      continuousAt_id.add continuousAt_const
    filter_upwards [hc.eventually H.source,h.near] with v hv hw
    rw [back,hw.projects,hv,add_sub_cancel_right]
  target := by
    rw [h.projects]
    have hz : Tendsto (back H.z δ) (𝓝 (project q' p' s (x+(δ,0)))) (𝓝 x) := by
      have hh := (H.target.self_of_nhds.1.1.continuousAt.sub
        (continuousAt_const (y := (δ,(0:V))))).tendsto
      change Tendsto (fun i => H.z i - (δ,(0:V))) _ _
      simpa only [Pi.sub_def,H.source.self_of_nhds,add_sub_cancel_right] using hh
    filter_upwards [H.target,hz.eventually h.near] with y hy hw
    exact lift_generated hy hw k

theorem lift_action (H : Generator q' p' (x+(δ,0)) s) (h : Match q p q' p' x δ) (k : ℝ) :
    action (liftGenerator H h k) x = action H (x+(δ,0)) - ⟪x.2,δ⟫ - k := by
  change adjusted H.S δ k (project q p s x) - s/2 * ⟪p x,p x⟫ = _
  rw [h.projects,adjusted,action,h.momentum.eq_of_nhds]
  simp only [project,Prod.snd_add,add_zero]
  ring

theorem lift_smooth (H : Generator q' p' (x+(δ,0)) s) (h : Match q p q' p' x δ)
    (k : ℝ) (hs : ContDiff ℝ ∞ H.S) : ContDiff ℝ ∞ (liftGenerator H h k).S :=
  hs.sub ((contDiff_snd.inner ℝ contDiff_const).add contDiff_const)

end BerryTabor.Canonical.PhaseBridge
