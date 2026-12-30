module

public import BerryTabor.RephaseGerms
public import BerryTabor.UnityPhysical
public import BerryTabor.TransportTori

@[expose] public section


/-!
# Local physical action parametrizations of a Liouville fibration

Only a neighbourhood of each regular torus needs a parametrization.
Fibres of an action map exhaust the original fibres on that neighbourhood.
-/
noncomputable section
namespace BerryTabor.Liouville
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Canonical Canonical.Unity Canonical.Unity.ActionCoordinates Canonical.Calibration
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {L : Liouville μ W ι b d}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    {A : ActionCoordinates P D} {B : ActionCoordinates P D'} {j k : ι} {x : X}

structure Parametrizes (L : Liouville μ W ι b d) (j : ι)
    (A : ActionCoordinates P D) : Prop where
  inside : ∀ u, A.phase u ∈ L.U j
  action : ∀ u, L.π j (A.phase u) = coord d u.val.2
  covers : ∀ y ∈ L.U j, (coord d).symm (L.π j y) ∈ D → ∃ u, A.phase u = y

def RegularCoordinates (L : Liouville μ W ι b d) (P : CotangentAtlas m d X I) : Prop :=
  ∀ j x, x ∈ L.U j →
    ∃ (D : Set (E d)) (A : ActionCoordinates P D),
      L.Parametrizes j A ∧ (coord d).symm (L.π j x) ∈ D

namespace Parametrizes

theorem action_value (h : L.Parametrizes j A) {u : Base D} (he : A.phase u = x) :
    (coord d).symm (L.π j x) = u.val.2 := by
  rw [← he,h.action,ContinuousLinearEquiv.symm_apply_apply]

theorem tube (h : L.Parametrizes j A) {K : Set (E d)} (hs : K ⊆ D) :
    A.tube K = L.U j ∩ (fun y => (coord d).symm (L.π j y)) ⁻¹' K := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨h.inside u,show (coord d).symm (L.π j (A.phase u)) ∈ K from by rw [h.action_value rfl]; exact hu⟩
  rintro ⟨hy,hk⟩
  obtain ⟨u,he⟩ := h.covers y hy (hs hk)
  exact ⟨u,show u.val.2 ∈ K from by rw [← h.action_value he]; exact hk,he⟩

theorem saturates (h : L.Parametrizes j A) (h' : L.Parametrizes k B) :
    A.Saturates B := by
  intro u v he w hw
  have he' : L.π j (A.phase u) = L.π j (A.phase w) := by rw [h.action,h.action,hw]
  have hv : A.phase u ∈ L.U k := he.symm ▸ h'.inside v
  obtain ⟨hk,heq⟩ := L.overlap j k _ _ (h.inside u) (h.inside w) he' hv
  have ha : (coord d).symm (L.π k (A.phase w)) = v.val.2 := by
    rw [← heq,h'.action_value he.symm]
  obtain ⟨z,hz⟩ := h'.covers _ hk (ha.symm ▸ v.property.2)
  exact ⟨z,hz.symm,(h'.action_value hz).symm.trans ha⟩

theorem near (h : L.Parametrizes j A) (hx : x ∈ L.U j)
    (hd : (coord d).symm (L.π j x) ∈ D) :
    ∀ᶠ y in 𝓝 x, ∃ u, A.phase u = y := by
  have hc : ContinuousAt (fun y => (coord d).symm (L.π j y)) x :=
    (coord d).symm.continuous.continuousAt.comp (L.submersion j x hx).contMDiffAt.continuousAt
  filter_upwards [(L.opened j).eventually_mem hx,hc.eventually (A.opened.eventually_mem hd)]
    with y hy hv
  exact h.covers y hy hv

end Parametrizes
end BerryTabor.Liouville
