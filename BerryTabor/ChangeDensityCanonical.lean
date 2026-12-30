module

public import BerryTabor.ChangeDensityCover
public import BerryTabor.PhaseBridgeLocal

@[expose] public section


/-!
# Existence of admissible overlaps from two canonical germs

For any nonlinear cotangent transition, the action primitives agree
after one scalar normalization. Thus the local representations used in
the finite synthesis result exist for every pair of sufficiently small
positive shears, with no assumption that the shears agree.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Set Filter Topology Metric Stationary
open scoped ContDiff RealInnerProductSpace
open PhaseBridge (action action_deriv normalized_generators)
variable {d : ℕ} {q p Q P : E d × E d → E d} {s t : ℝ} {a : E d × E d}
    {F : E d → E d} (G : Generator q p a t) (H : Generator Q P a s)

theorem action_germ_change (hf : Change q p Q P a F) (h : action G a = action H a) :
    action G =ᶠ[𝓝 a] action H := by
  have hd : ∀ᶠ x in 𝓝 a, ∀ v, ⟪P x,fderiv ℝ Q x v⟫ = ⟪p x,fderiv ℝ q x v⟫ := by
    filter_upwards [eventually_eventually_nhds.mpr hf.lifted,
      Inertia.recenter_near G] with x hx hg v
    have hc := (Inertia.canonical hg.choose).1.differentiableAt (by simp)
    have he : Q =ᶠ[𝓝 x] F ∘ q := hx.mono (fun _ hy => hy.1.symm)
    rw [he.fderiv_eq,fderiv_comp _ (hf.smooth.differentiable (by simp) _) hc,
      ContinuousLinearMap.comp_apply,hx.self_of_nhds.2]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((action_deriv G).and ((action_deriv H).and hd))
  have he : EqOn (action G) (action H) (ball a r) := by
    refine isOpen_ball.eqOn_of_fderiv_eq (convex_ball a r).isPreconnected
      (fun x hx => (hb hx).1.1.differentiableWithinAt)
      (fun x hx => (hb hx).2.1.1.differentiableWithinAt) ?_ (mem_ball_self hr) h
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    rw [(hb hx).1.2 v,(hb hx).2.1.2 v,(hb hx).2.2 v]
  exact Eventually.mono (ball_mem_nhds a hr) (fun _ hx => he hx)

theorem primitive_change (hf : Change q p Q P a F) (h : action G a = action H a) :
    SamePrimitive G H := by
  refine ⟨fun x => action G x - ⟪x.1,x.2⟫,?_,?_⟩
  · filter_upwards with x
    rw [action]
    ring
  · filter_upwards [action_germ_change G H hf h] with x hx
    rw [hx,action]
    ring

theorem canonical_overlaps (hl : ∀ᶠ x in 𝓝 a, CanonicalAt q p x)
    (hr : ∀ᶠ x in 𝓝 a, CanonicalAt Q P x) (hf : Change q p Q P a F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0:ℝ) ε, ∀ s ∈ Ioo (0:ℝ) ε,
      ∃ U : Overlap d, U.a = a ∧ U.q = q ∧ U.p = p ∧ U.Q = Q ∧ U.P = P ∧
        U.t = t ∧ U.s = s ∧ U.F = F := by
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((normalized_generators hl).and (normalized_generators hr))
  refine ⟨ε,hε,fun t ht s hs => ?_⟩
  obtain ⟨L,hL,h₀⟩ := (he ht).1
  obtain ⟨R,hR,h₁⟩ := (he hs).2
  exact ⟨⟨q,p,Q,P,a,t,s,L,R,F,hf,hL,hR,primitive_change L R hf (h₀.trans h₁.symm)⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end BerryTabor.Canonical.Transport
