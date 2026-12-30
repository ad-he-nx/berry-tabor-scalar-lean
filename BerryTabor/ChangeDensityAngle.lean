module

public import BerryTabor.CanonicalAngleFourier
public import BerryTabor.PhaseBridgeRatio
public import BerryTabor.PhaseBridgeCenter

@[expose] public section


/-!
# Jacobian of the angular chart on the action diagonal

The inverse angular chart agrees there with the mixed projection at
fixed action. Its determinant is exactly the determinant of that
projection including the unchanged action coordinates.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Filter Topology Stationary
open scoped RealInnerProductSpace ContDiff
open PhaseBridge (jac det_triangular)

variable {d : ℕ} {q p : E d × E d → E d} {t : ℝ} {a : E d × E d}
    (G : Generator q p a t) (c : Fiber.Chart (averageAngle G.S))

theorem back_germ (hc : marker (project q p t a) ∈ c.domain) :
    c.back (0,a.2,a.2) =ᶠ[𝓝 a.1] fun x => (project q p t (x,a.2)).1 := by
  have h := G.target.self_of_nhds.1.2.1
  rw [G.source.self_of_nhds] at h
  have hx : Tendsto (fun x => (x,a.2)) (𝓝 a.1) (𝓝 a) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hy := (h.derivative t).continuousAt.tendsto.comp hx
  have hm : Continuous (marker (m := d)) := by unfold marker; fun_prop
  have hz := (hm.tendsto _).comp hy
  filter_upwards [hy.eventually G.target,hx.eventually G.source,
    hz.eventually (c.domain_open.eventually_mem hc)] with x he hg hh
  let y := project q p t (x,a.2)
  change GeneratedAt q p t G.z G.S y at he
  change G.z y = (x,a.2) at hg
  have hu : c.e (marker y) = ((0,a.2,a.2),x) := by
    rw [c.eqn,Fiber.total,angle_first he,hg]
    rfl
  have hv := c.e.left_inv (c.subset_source hh)
  change c.e.symm (c.e (marker y)) = marker y at hv
  rw [hu] at hv
  exact congrArg Prod.snd hv

theorem angle_density (hc : marker (project q p t a) ∈ c.domain) :
    c.density ((0,a.2,a.2),a.1) = |(jac q p t a).det| := by
  have hh : ((0,a.2,a.2),a.1) ∈ c.D := by
    have hu : c.e (marker (project q p t a)) = ((0,a.2,a.2),a.1) := by
      rw [c.eqn,Fiber.total,angle_first G.target.self_of_nhds,G.source.self_of_nhds]
      rfl
    rw [← hu]
    obtain ⟨w,hw,he⟩ := hc
    rwa [← he,c.e.right_inv (c.target hw)]
  rw [Fiber.Chart.density,c.transverse_eq hh]
  have h := G.target.self_of_nhds.1.2.1
  rw [G.source.self_of_nhds] at h
  have hx := (hasFDerivAt_id (𝕜 := ℝ) a.1).prodMk (hasFDerivAt_const a.2 a.1)
  have hy := ((h.derivative t).comp a.1 hx).fst
  have hz := (hy.congr_of_eventuallyEq (back_germ G c hc)).fderiv
  let B := (ContinuousLinearMap.fst ℝ (E d) (E d)).comp ((jac q p t a).comp
    (ContinuousLinearMap.inr ℝ (E d) (E d)))
  let I := ContinuousLinearMap.id ℝ (E d)
  have hl (x : E d) : jac q p t a (x,0) = (fderiv ℝ (c.back (0,a.2,a.2)) a.1 x,0) := by
    rw [hz]
    rfl
  have hr (v : E d) : jac q p t a (0,v) = (B v,I v) := rfl
  have hi : I.det = 1 := LinearMap.det_id
  rw [det_triangular _ _ _ _ hl hr,hi,mul_one]

end BerryTabor.Canonical.Transport
