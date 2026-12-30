module

public import BerryTabor.CanonicalColumn
public import BerryTabor.CanonicalPatch
public import BerryTabor.LeftPacket

@[expose] public section


/-! # Emission into a prescribed action, integrated over the auxiliary variable -/
noncomputable section
namespace BerryTabor.Canonical
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}


def state (S : E m × E m → ℝ) (t : ℝ) (a : Input m → ℂ) (h : ℝ) (J x : E m) :=
  ∫ η : E m, Left.wave (phase S t) a h (η,J) x

theorem state_eq (hs : ContDiff ℝ ∞ S) {a : Input m → ℂ} (ha : ContDiff ℝ ∞ a)
    (t h : ℝ) (J x : E m) :
    state S t a h J x = Left.packet (volume.prod (Measure.dirac J)) (phase S t) a h x := by
  let f (z : E m × E m) := Left.wave (phase S t) a h z x
  have hc : Continuous f := by
    have hc := ha.continuous
    have hd := (smooth_phase hs t).continuous
    unfold f Left.wave Bilinear.oscillation
    fun_prop
  change _ = ∫ z, f z ∂volume.prod (Measure.dirac J)
  rw [Measure.prod_dirac,integral_map (by fun_prop) hc.aestronglyMeasurable]
  rfl

theorem state_compose (hs : ContDiff ℝ ∞ S) {a : Input m → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    {b : Left.Data m → ℂ} (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) (t : ℝ) :
    ∃ c : Input m → ℂ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      (∀ h : ℝ, 0 < h → ∀ J x, Left.action b h x (state S t a h J) = state S t c h J x) ∧
      (∀ x y, c (0,x,y) = b (0,x,momentum t (x,y)) * a (0,x,y)) := by
  obtain ⟨c,hc,hcc,he,hp⟩ := Left.compose_packet (smooth_phase hs t) ha hca hb hcb
  refine ⟨c,hc,hcc,?_,?_⟩
  · intro h hh J x
    rw [funext (state_eq hs ha t h J),state_eq hs hc t h J]
    exact he _ _ hh x
  · intro x y
    apply hp
    intro v
    have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y))).fst.sub hasFDerivAt_fst
    have hd := ((hs.differentiable (by simp)) y).hasFDerivAt
    have hg := HasFDerivAt.comp (f := Prod.snd) (x,y) hd
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
    have hh := hg.sub ((hu.inner ℝ hu).const_mul ((2*t)⁻¹))
    rw [show fderiv ℝ (phase S t) (x,y) = _ from hh.fderiv]
    change fderiv ℝ S y 0 - (2*t)⁻¹ *
      (⟪y.1-x,0-v⟫ + ⟪0-v,y.1-x⟫) = _
    rw [real_inner_comm (y.1-x) (0-v)]
    simp only [map_zero,zero_sub,inner_neg_right,momentum,real_inner_smul_left,mul_inv_rev]
    ring

end BerryTabor.Canonical

