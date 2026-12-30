module

public import BerryTabor.UnityActionNull

@[expose] public section


/-! # Energy has no atoms on a regular torus window -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [SecondCountableTopology X] [BorelSpace X] [CompactSpace M]
    (T : TorusCover μ W P ι) (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)
    {f : X → ℝ}

include h hv

theorem energy_null (hf : T.SmoothInvariant f) (hr : T.Regular f)
    {S : Set ℝ} (hs : MeasurableSet S) (hz : volume S = 0) :
    μ ((f ⁻¹' S) ∩ W) = 0 := by
  let U := ⋃ i, range (T.A i).phase
  have he : (f ⁻¹' S) ∩ W =ᵐ[μ] (f ⁻¹' S) ∩ U := by
    filter_upwards [T.full] with x hx
    exact and_congr_right' hx.symm
  rw [measure_congr he]
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
  have ho := (T.A i).range_open h
  have hu : ∀ᵐ z ∂μ.restrict (range (T.A i).phase),
      T.profile f i ((T.A i).action z) ∉ S := by
    refine ae_of_ae_map (p := fun y => T.profile f i y ∉ S) ((T.A i).action_measurable h).aemeasurable ?_
    rw [T.action_volume h hv i]
    exact Probe.Jets.projection_null (T.domain_open i) (profile_smooth h hf i)
      (T.action_hessian h hv hf hr i) hs hz
  have ht : ∀ᵐ z ∂μ.restrict (range (T.A i).phase), f z ∉ S := by
    filter_upwards [hu,ae_restrict_mem ho.measurableSet] with z hz hz'
    rwa [profile_eq hf hz']
  have he' : μ (f ⁻¹' S ∩ range (T.A i).phase) = 0 := by
    rw [← Measure.restrict_apply' ho.measurableSet]
    simpa [ae_iff,Set.preimage] using ht
  refine ⟨_,inter_mem_nhdsWithin _ (ho.mem_nhds hi),?_⟩
  exact measure_mono_null (t := f ⁻¹' S ∩ range (T.A i).phase) (fun _ hx => ⟨hx.1.1,hx.2⟩) he'

theorem level_null (hf : T.SmoothInvariant f) (hr : T.Regular f)
    (a : ℝ) (ha : f ⁻¹' {a} ⊆ W) : μ (f ⁻¹' {a}) = 0 := by
  rw [← inter_eq_left.mpr ha]
  exact T.energy_null h hv hf hr (measurableSet_singleton a) (measure_singleton a)

end BerryTabor.Canonical.Unity.TorusCover
