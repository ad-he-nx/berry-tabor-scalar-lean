module

public import BerryTabor.RephaseSaturated

@[expose] public section


/-! # The angular lift obtained from saturated physical action maps -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    {A : ActionCoordinates P D} {B : ActionCoordinates P D'}
    {x : Cover D} {y : Cover D'} {u : Base D} {v : Base D'}

theorem germ_at (h : A.Saturates B) (he : A.phase (projectBase x) = B.phase (projectBase y)) :
    ∃ k : E d × E d → E d, ∀ᶠ z in 𝓝 x.val,
      CanonicalAt k (A.newAction B ∘ Prod.snd) z ∧
      A.newAngle B z = Angular.project (coord d (k z)) := by
  obtain ⟨H,-,hc,hm⟩ := phase_transition he
  have ha : A.newAction B ∘ Prod.snd =ᶠ[𝓝 x.val] fun z => (H z).2 := by
    filter_upwards [hm] with z hz
    obtain ⟨hz,hw,hz'⟩ := hz
    exact action_at h hz'
  refine ⟨fun z => (H z).1,?_⟩
  filter_upwards [hc,ha.eventuallyEq_nhds,hm] with z hc' ha' hm'
  obtain ⟨hz,hw,hz'⟩ := hm'
  refine ⟨⟨hc'.1,hc'.2.1.congr_of_eventuallyEq ha',?_⟩,angle_at hz'⟩
  rw [ha'.fderiv_eq]
  exact hc'.2.2

theorem fiber_germs (h : A.Saturates B) (he : A.phase u = B.phase v) :
    AngularGerms (A.newAngle B) (A.newAction B) u.val.2 := by
  intro t
  let x : Cover D := ⟨(t,u.val.2),mem_univ _,u.property.2⟩
  obtain ⟨z,hz,-⟩ := h u v he (projectBase x) rfl
  obtain ⟨y,rfl⟩ := projectBase_surjective z
  exact germ_at h hz

theorem nearby_fibers (he : A.phase u = B.phase v) :
    ∀ᶠ a in 𝓝 u.val.2, ∃ (w : Base D) (z : Base D'), w.val.2 = a ∧ A.phase w = B.phase z := by
  obtain ⟨x,rfl⟩ := projectBase_surjective u
  obtain ⟨y,rfl⟩ := projectBase_surjective v
  obtain ⟨H,-,-,hm⟩ := phase_transition he
  have ht : Tendsto (fun a => (x.val.1,a)) (𝓝 (projectBase x).val.2) (𝓝 x.val) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [ht.eventually hm] with a ha
  obtain ⟨hw,hz,h⟩ := ha
  exact ⟨_,_,rfl,h⟩

theorem torus_lift (h : A.Saturates B) (he : A.phase u = B.phase v) :
    Nonempty (TorusTransition.Lift u.val.2 (A.newAction B)) := by
  apply angular_lift (angle := A.newAngle B)
  · filter_upwards [nearby_fibers he] with a ha
    obtain ⟨w,z,rfl,hw⟩ := ha
    exact fiber_germs h hw
  filter_upwards [A.opened.eventually_mem u.property.2] with a ha
  exact angle_periodic A B a ha

end BerryTabor.Canonical.Unity.ActionCoordinates
