module

public import BerryTabor.ScalarActionVolume

@[expose] public section


/-! # The Hessian is nonsingular for Lebesgue almost every action in each original chart -/
noncomputable section
namespace BerryTabor.Probe.Jets
open Set Topology Filter
open scoped ContDiff
variable {d : ℕ} {D : Set (Action d)}

theorem determinant_open {g : Action d → ℝ} (hd : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) :
    IsOpen (D ∩ {y | (hessian g y).det ≠ 0}) := by
  have hc : ContinuousOn (fun y => (hessian g y).det) D := by
    have hu : Continuous (fun z : Fin d → Fin d → ℝ => (Matrix.of z).det) :=
      Continuous.matrix_det (A := fun z => Matrix.of z) continuous_id
    intro x hx
    apply ContinuousAt.continuousWithinAt
    refine hu.continuousAt.comp (f := fun z i j => part i (part j g) z) ?_
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have ha := hg.contDiffAt (hd.mem_nhds hx)
    have hb : ContDiffAt ℝ ∞ (part j g) x :=
      (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact ((hb.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := Pi.single i (1:ℝ)))).continuousAt
  exact hc.isOpen_inter_preimage hd isClosed_singleton.isOpen_compl

end BerryTabor.Probe.Jets

namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    (T : TorusCover μ W P ι)
open Rare.Box (Point)

variable [BorelSpace X] [CompactSpace M] (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)

include h hv in
theorem action_hessian {f : X → ℝ} (hf : T.SmoothInvariant f) (hr : T.Regular f) (i : ι) :
    ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile f i) y).det ≠ 0 := by
  let G := T.Domain i ∩ {y | (Probe.Jets.hessian (T.profile f i) y).det ≠ 0}
  have hg : IsOpen G := Probe.Jets.determinant_open (T.domain_open i) (profile_smooth h hf i)
  suffices hh : ∀ᵐ y ∂volume.restrict (T.Domain i), y ∈ G from hh.mono fun _ hy => hy.2
  rw [← T.action_volume h hv i,ae_map_iff ((T.A i).action_measurable h).aemeasurable
    (show MeasurableSet {y | y ∈ G} from hg.measurableSet)]
  have he := ae_restrict_of_ae_restrict_of_subset (T.inside i) hr
  filter_upwards [he,ae_restrict_mem ((T.A i).range_open h).measurableSet] with x hx hx'
  exact ⟨T.action_mem hx',hx i hx' _ (profile_germ h hf hx')⟩

end BerryTabor.Canonical.Unity.TorusCover
