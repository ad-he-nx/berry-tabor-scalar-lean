module

public import BerryTabor.RephaseLinear

@[expose] public section


/-!
# Recovering an angular lift from local symplectic changes

The difference between the new angle and its linear part is locally
constant as a function on the angular cover with values in the torus.
Connectedness makes the difference constant globally on the cover.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary TorusTransition Metric IntegralActions Toroidal
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {a s t : E d} {f : E d → E d} {g k : E d × E d → E d}
    {angle : E d × E d → Angular.Angle d}

def AngularGerms (angle : E d × E d → Angular.Angle d) (f : E d → E d) (a : E d) :=
  ∀ t, ∃ k : E d × E d → E d, ∀ᶠ z in 𝓝 (t,a),
    CanonicalAt k (f ∘ Prod.snd) z ∧ angle z = Angular.project (coord d (k z))

theorem angular_local (ha : AngularGerms angle f a) (hg : CanonicalAt g (f ∘ Prod.snd) (s,a)) :
    IsLocallyConstant (fun t => angle (t,a) -
      Angular.project (coord d (angularBlock g s a t))) := by
  let L := angularBlock g s a
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  obtain ⟨k,hk⟩ := ha t
  have hc : Tendsto (fun u => (u,a)) (𝓝 t) (𝓝 (t,a)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp (hc.eventually hk)
  have he (u) (hu : u ∈ ball t r) : HasFDerivAt (fun v => k (v,a)) L u := by
    have hh := angular_derivative (h u hu).1
    rwa [angular_unique (h u hu).1 hg] at hh
  obtain ⟨v,hv⟩ := isOpen_ball.exists_eq_add_of_fderiv_eq (convex_ball t r).isPreconnected
    (show DifferentiableOn ℝ (fun u => k (u,a)) (ball t r) from
      fun u hu => (he u hu).differentiableAt.differentiableWithinAt)
    L.differentiable.differentiableOn
    (fun u hu => (he u hu).fderiv.trans L.hasFDerivAt.fderiv.symm)
  have hval (u) (hu : u ∈ ball t r) :
      angle (u,a) - Angular.project (coord d (L u)) = Angular.project (coord d v) := by
    have hh : k (u,a) = L u + v := hv hu
    rw [(h u hu).2,hh,map_add,Angular.project_add,add_sub_cancel_left]
  filter_upwards [ball_mem_nhds _ hr] with u hu
  exact (hval u hu).trans (hval t (mem_ball_self hr)).symm

theorem angular_winding (ha : AngularGerms angle f a)
    (hg : CanonicalAt g (f ∘ Prod.snd) (s,a))
    (hw : ∀ i, angle (TorusTransition.axis i,a) = angle (0,a)) (i j : Fin d) :
    ∃ z : ℤ, (angularBlock g s a (TorusTransition.axis i) - angularBlock g s a 0) j = z := by
  have he := (angular_local ha hg).apply_eq_of_preconnectedSpace (TorusTransition.axis i) 0
  rw [hw] at he
  obtain ⟨k,hk⟩ := angle_deck (x := angularBlock g s a (TorusTransition.axis i)) (y := angularBlock g s a 0)
    (sub_right_inj.mp he)
  refine ⟨k j,?_⟩
  rw [hk,add_sub_cancel_left]
  exact congrFun (integerAction_coord d k) j

end BerryTabor.Canonical.Transport.Rephase
