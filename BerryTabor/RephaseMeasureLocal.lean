module

public import BerryTabor.RephaseMeasureCell
public import BerryTabor.RephaseSymplecticVolume

@[expose] public section


/-! # Phase volume in a single position chart -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Toroidal.FourierLocal
open scoped ContDiff
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)} (A : ActionCoordinates P D)
    {i : I} {S : Set X}

theorem native_image (hs : S ⊆ range A.phase) (i : I) :
    A.pair i '' A.liftedSet S = P.read i '' S := by
  ext w
  constructor
  · rintro ⟨z,⟨hz,-,hu⟩,rfl⟩
    exact ⟨_,hu,A.read_phase i ⟨_,hz⟩⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨x,hx,rfl⟩ := A.cell_preimage hu (hs hu)
  exact ⟨_,hx,(A.read_phase i x).symm⟩

theorem native_injective (hi : S ⊆ P.domain i) : InjOn (A.pair i) (A.liftedSet S) := by
  rintro x ⟨hx,hc,hu⟩ y ⟨hy,hc',hv⟩ he
  let z : Cover D := ⟨x,hx⟩
  let w : Cover D := ⟨y,hy⟩
  have hh : projectBase z = projectBase w := A.injective
    ((A.physical_phase (x := z) (hi hu)).symm.trans
      ((congrArg (P.physical i) he).trans (A.physical_phase (x := w) (hi hv))))
  have heq : torus x.1 = torus y.1 := congrArg (fun v : Base D => v.val.1) hh
  refine Prod.ext ?_ (congrArg (fun v : Base D => v.val.2) hh)
  rw [← rep_torus hc,heq,rep_torus hc']

theorem native_derivative (hi : S ⊆ P.domain i) (z : E d × E d) (hz : z ∈ A.liftedSet S) :
    HasFDerivAt (A.pair i) ((fderiv ℝ (A.q i) z).prod (fderiv ℝ (A.p i) z)) z ∧
      |((fderiv ℝ (A.q i) z).prod (fderiv ℝ (A.p i) z)).det| = 1 := by
  obtain ⟨hz,-,hu⟩ := hz
  have hc := A.canonical i ⟨z,hz⟩ (hi hu)
  exact ⟨((hc.1.differentiableAt (by simp)).hasFDerivAt).prodMk
    ((hc.2.1.differentiableAt (by simp)).hasFDerivAt),hc.2.2.volume⟩

theorem measure_chart [TopologicalSpace X] [ChartedSpace (Space b) X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (h : P.Smooth b) (hv : P.PhaseVolume μ)
    (hm : MeasurableSet S) (hs : S ⊆ range A.phase) (hi : S ⊆ P.domain i) :
    μ S = volume (A.liftedSet S) := by
  let : (volume : Measure (E d × E d)).IsAddHaarMeasure := by
    rw [← (Bilinear.split_volume d).map_eq]
    exact (Bilinear.split d).isAddHaarMeasure_map volume
  let f' (z : E d × E d) := (fderiv ℝ (A.q i) z).prod (fderiv ℝ (A.p i) z)
  have he : ∀ z ∈ A.liftedSet S, HasFDerivWithinAt (A.pair i) (f' z) (A.liftedSet S) z :=
    fun z hz => (A.native_derivative hi z hz).1.hasFDerivWithinAt
  rw [hv i S hi hm,← A.native_image hs i,
    ← lintegral_abs_det_fderiv_eq_addHaar_image volume (A.lifted_measurable h hm) he
      (A.native_injective hi)]
  have heq : (fun z => ENNReal.ofReal |(f' z).det|) =ᵐ[volume.restrict (A.liftedSet S)]
      (fun _ => 1) := by
    filter_upwards [ae_restrict_mem (A.lifted_measurable h hm)] with z hz
    rw [show |(f' z).det| = 1 from (A.native_derivative hi z hz).2,ENNReal.ofReal_one]
  rw [lintegral_congr_ae heq]
  simp

end BerryTabor.Canonical.Unity.ActionCoordinates
