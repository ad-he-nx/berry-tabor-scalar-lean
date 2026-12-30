module

public import BerryTabor.PhaseBridgeMorse
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-!
# One scalar normalization makes any two generating functions compatible

Subtracting the shear correction from a generating function and pulling
it back by the mixed projection gives an intrinsic germ up to an additive
constant. Equality of its value at one point suffices for the two-shear
construction. This is a local statement and does not assume a global
primitive on the original manifold.
-/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p : V × V → V} {s t : ℝ} {a : V × V}
    (G : Generator q p a t) (H : Generator q p a s)

def action (x : V × V) := G.S (project q p t x) - t/2 * ⟪p x,p x⟫

theorem action_deriv :
    ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (action G) x ∧
      ∀ v, fderiv ℝ (action G) x v =
        ⟪p x,fderiv ℝ q x v⟫ + ⟪x.1,v.2⟫ := by
  have hc := G.target.self_of_nhds.1.2.1
  rw [G.source.self_of_nhds] at hc
  filter_upwards [G.source,(hc.derivative t).continuousAt.eventually G.target] with x hx hy
  have hg := hy.1.2.1
  rw [hx] at hg
  have hf := hy.2.2.comp x (hg.derivative t)
  have hp := (hg.2.1.differentiableAt (by simp)).hasFDerivAt
  have hd := hf.sub ((hp.inner ℝ hp).const_mul (t/2))
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  rw [show fderiv ℝ (action G) x = _ from hd.fderiv]
  change ⟪p (G.z (project q p t x)),fderiv ℝ q x v + t • fderiv ℝ p x v⟫ +
      ⟪(G.z (project q p t x)).1,v.2⟫ - t/2 *
      (⟪p x,fderiv ℝ p x v⟫ + ⟪fderiv ℝ p x v,p x⟫) = _
  rw [hx,inner_add_right,real_inner_smul_right,real_inner_comm (p x) (fderiv ℝ p x v)]
  ring

theorem action_germ (h : action G a = action H a) : action G =ᶠ[𝓝 a] action H := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((action_deriv G).and (action_deriv H))
  have he : EqOn (action G) (action H) (ball a r) := by
    refine isOpen_ball.eqOn_of_fderiv_eq (convex_ball a r).isPreconnected
      (fun x hx => (hb hx).1.1.differentiableWithinAt)
      (fun x hx => (hb hx).2.1.differentiableWithinAt) ?_ (mem_ball_self hr) h
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    exact ((hb hx).1.2 v).trans ((hb hx).2.2 v).symm
  exact Eventually.mono (ball_mem_nhds a hr) (fun _ hx => he hx)

theorem primitive_iff : SamePrimitive G H ↔ action G a = action H a := by
  constructor
  · rintro ⟨F,hg,hh⟩
    rw [action,action,hg.self_of_nhds,hh.self_of_nhds]
    ring
  · intro h
    refine ⟨fun x => action G x - ⟪x.1,x.2⟫,?_,?_⟩
    · filter_upwards with x
      rw [action]
      ring
    · filter_upwards [action_germ G H h] with x hx
      rw [hx,action]
      ring

def normalize : Generator q p a t where
  pos := G.pos
  z := G.z
  S y := G.S y - action G a
  source := G.source
  target := by
    filter_upwards [G.target] with y hy
    exact ⟨hy.1,hy.2.1.sub contDiffAt_const,hy.2.2.sub_const _⟩

theorem normalize_zero : action (normalize G) a = 0 := by
  change G.S (project q p t a) - action G a - _ = _
  rw [action]
  ring

theorem normalized : SamePrimitive (normalize G) (normalize H) :=
  (primitive_iff _ _).mpr ((normalize_zero G).trans (normalize_zero H).symm)

end BerryTabor.Canonical.PhaseBridge
