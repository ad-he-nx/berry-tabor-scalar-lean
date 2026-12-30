module

public import BerryTabor.RephaseWinding

@[expose] public section


/-! # A canonical torus lift on an open action overlap -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary TorusTransition IntegralActions Toroidal
open scoped ContDiff
variable {d : ℕ} {a : E d} {f : E d → E d} {angle : E d × E d → Angular.Angle d}

theorem angular_lift (ha : ∀ᶠ u in 𝓝 a, AngularGerms angle f u)
    (hw : ∀ᶠ u in 𝓝 a, ∀ i, angle (TorusTransition.axis i,u) = angle (0,u)) :
    Nonempty (TorusTransition.Lift a f) := by
  obtain ⟨g,hg⟩ := ha.self_of_nhds 0
  have hc : ContinuousAt (fun u : E d => ((0 : E d),u)) a :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hk : ∀ᶠ u in 𝓝 a, CanonicalAt g (f ∘ Prod.snd) (0,u) :=
    (hc.eventually hg).mono fun _ h => h.1
  refine ⟨⟨fun u => angularBlock g 0 u,?_,?_,hk.mono (fun _ h => angular_mixed h),?_⟩⟩
  · intro t
    have hh := (hg.self_of_nhds.1.1.fderiv_right (m := 1) (by simp)).continuousAt
    exact (hh.comp hc).clm_apply (continuousAt_const (y := (t,(0 : E d))))
  · exact hk.mono fun _ h => (lifted_base h).differentiableAt (by simp)
  filter_upwards [ha,hw,hk] with u hu hv hd
  exact angular_winding hu hd hv

end BerryTabor.Canonical.Transport.Rephase
