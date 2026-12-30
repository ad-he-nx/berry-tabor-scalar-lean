module

public import BerryTabor.RephaseLift
public import BerryTabor.UnityAction

@[expose] public section


/-!
# Changes of lifted regular coordinates in the physical cotangent atlas

At each common phase point, the two position and momentum maps in
any chart through its projection give a smooth canonical transition.
No assumption of a global lifting of the angle is used.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D D' : Set (E d)}
    {A : ActionCoordinates P D} {B : ActionCoordinates P D'}
    {i : I} {x : Cover D} {y : Cover D'}

theorem physical_near (h : A.base (projectBase x) ∈ (P.chart i).e.source) :
    ∀ᶠ z in 𝓝 x.val, ∃ hz : z ∈ univ ×ˢ D,
      A.base (projectBase ⟨z,hz⟩) ∈ (P.chart i).e.source := by
  have he := (isOpen_univ.prod A.opened).isOpenMap_subtype_val _
    (((P.chart i).e.open_source.preimage A.continuous).preimage projectBase_continuous)
  filter_upwards [he.eventually_mem (show x.val ∈ _ from ⟨x,h,rfl⟩)] with z hz
  obtain ⟨w,hw,rfl⟩ := hz
  exact ⟨w.property,hw⟩

theorem canonical_near (h : A.base (projectBase x) ∈ (P.chart i).e.source) :
    ∀ᶠ z in 𝓝 x.val, CanonicalAt (A.q i) (A.p i) z := by
  filter_upwards [physical_near h] with z hz
  obtain ⟨hz,he⟩ := hz
  exact A.canonical i ⟨z,hz⟩ he

theorem phase_transition (he : A.phase (projectBase x) = B.phase (projectBase y)) :
    ∃ H : E d × E d → E d × E d, H x.val = y.val ∧
      (∀ᶠ z in 𝓝 x.val, CanonicalAt (fun z => (H z).1) (fun z => (H z).2) z) ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (hz : z ∈ univ ×ˢ D) (hw : H z ∈ univ ×ˢ D'),
        A.phase (projectBase ⟨z,hz⟩) = B.phase (projectBase ⟨H z,hw⟩) := by
  obtain ⟨i,hi⟩ := P.cover (A.base (projectBase x))
  have hj : B.base (projectBase y) ∈ (P.chart i).e.source := by
    unfold base
    rwa [← he]
  have hq : A.q i x.val = B.q i y.val := by rw [position,position,base,base,he]
  have hp : A.p i x.val = B.p i y.val := by rw [momentum,momentum,he]
  obtain ⟨H,hH,hc,hm⟩ := transition (canonical_near hi) (canonical_near hj) hq hp
  have ht : Tendsto H (𝓝 x.val) (𝓝 y.val) := by
    rw [← hH]
    exact (hc.self_of_nhds.1.continuousAt.prodMk_nhds hc.self_of_nhds.2.1.continuousAt)
  refine ⟨H,hH,hc,?_⟩
  filter_upwards [physical_near hi,ht.eventually (physical_near hj),hm] with z hz hw h
  obtain ⟨hz,hz'⟩ := hz
  obtain ⟨hw,hw'⟩ := hw
  refine ⟨hz,hw,?_⟩
  have heq : A.q i (⟨z,hz⟩ : Cover D).val = B.q i (⟨H z,hw⟩ : Cover D').val := h.1
  have hep : A.p i (⟨z,hz⟩ : Cover D).val = B.p i (⟨H z,hw⟩ : Cover D').val := h.2
  rw [position,position,base,base] at heq
  rw [momentum,momentum] at hep
  exact (P.inverse i _ hz').symm.trans ((congrArg (P.physical i) (Prod.ext heq hep)).trans
    (P.inverse i _ hw'))

end BerryTabor.Canonical.Unity.ActionCoordinates
