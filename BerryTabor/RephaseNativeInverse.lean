module

public import BerryTabor.RephaseReadPhase

@[expose] public section


/-! # The inverse action projection in native cotangent coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)} (A : ActionCoordinates P D)

theorem inverse_pair {i : I} {x : Cover D} (hi : A.base (projectBase x) ∈ (P.chart i).e.source) :
    ∃ e : OpenPartialHomeomorph (E d × E d) (E d × E d), (e : _ → _) = A.pair i ∧
      x.val ∈ e.source ∧ ∀ᶠ u in 𝓝 (A.pair i x.val), ContDiffAt ℝ ∞ e.symm u := by
  have hc := canonical_near hi
  have h := hc.self_of_nhds
  let T := (LinearEquiv.ofBijective _ (symplectic_bijective h.2.2)).toContinuousLinearEquiv
  have hs : ∀ᶠ u in 𝓝 x.val, ContDiffAt ℝ ∞ (A.pair i) u :=
    hc.mono fun _ hv => hv.1.prodMk hv.2.1
  have hd : HasFDerivAt (A.pair i) T.toContinuousLinearMap x.val :=
    ((h.1.differentiableAt (by simp)).hasFDerivAt).prodMk
      (h.2.1.differentiableAt (by simp)).hasFDerivAt
  exact near_equiv hs hd

def nativeAction (i : I) (w : E d × E d) := (A.coords (P.physical i w)).2

theorem inverse_action {i : I} {x : Cover D} (hi : A.base (projectBase x) ∈ (P.chart i).e.source) :
    ContDiffAt ℝ ∞ (A.nativeAction i) (A.pair i x.val) ∧
      ∀ᶠ u in 𝓝 (A.pair i x.val), P.physical i u ∈ A.tube {A.nativeAction i u} := by
  obtain ⟨e,he,hx,hs⟩ := A.inverse_pair hi
  have hy : A.pair i x.val ∈ e.target := by rw [← he]; exact e.map_source hx
  have ht := (e.continuousAt_symm hy).tendsto
  rw [show e.symm (A.pair i x.val) = x.val by rw [← he,e.left_inv hx]] at ht
  have hu : ∀ᶠ u in 𝓝 (A.pair i x.val), ∃ hw : e.symm u ∈ univ ×ˢ D,
      P.physical i u = A.phase (projectBase ⟨e.symm u,hw⟩) := by
    filter_upwards [ht.eventually (physical_near hi),e.open_target.eventually_mem hy] with u hu hv
    obtain ⟨hw,hm⟩ := hu
    have hh := A.physical_phase (x := ⟨_,hw⟩) hm
    have hh' : A.pair i (e.symm u) = u := by rw [← he,e.right_inv hv]
    exact ⟨hw,(congrArg (P.physical i) hh'.symm).trans hh⟩
  have ha : A.nativeAction i =ᶠ[𝓝 (A.pair i x.val)] fun u => (e.symm u).2 := by
    filter_upwards [hu] with u hu
    obtain ⟨hw,hm⟩ := hu
    rw [nativeAction,hm,coords_phase]
    rfl
  refine ⟨hs.self_of_nhds.snd.congr_of_eventuallyEq ha,?_⟩
  filter_upwards [hu,ha] with u hu he
  obtain ⟨hw,hm⟩ := hu
  exact ⟨projectBase ⟨e.symm u,hw⟩,he.symm,hm.symm⟩

end BerryTabor.Canonical.Unity.ActionCoordinates
