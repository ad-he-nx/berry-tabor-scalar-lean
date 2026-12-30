module

public import BerryTabor.RephaseNativeInverse

@[expose] public section


/-! # The open phase domain and its two compact cutoffs -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)} (A : ActionCoordinates P D)

def nativeDomain (i : I) := P.product i ∩ (P.physical i) ⁻¹' range A.phase

theorem inverse_native {i : I} {w : E d × E d} (hw : w ∈ A.nativeDomain i) :
    ContDiffAt ℝ ∞ (A.nativeAction i) w ∧
      ∀ᶠ u in 𝓝 w, P.physical i u ∈ A.tube {A.nativeAction i u} := by
  obtain ⟨hu,u,he⟩ := hw
  obtain ⟨x,rfl⟩ := projectBase_surjective u
  have hh : A.base (projectBase x) ∈ (P.chart i).e.source := by
    rw [base,he]
    exact P.physical_maps i hu
  have ht := A.inverse_action hh
  rwa [← A.read_phase i x,he,P.physical_back i hu] at ht

theorem native_open (i : I) : IsOpen (A.nativeDomain i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  filter_upwards [(P.product_open i).eventually_mem hw.1,(A.inverse_native hw).2] with u hu hv
  exact ⟨hu, (image_subset_range _ _) hv⟩

theorem native_compact [T2Space M] (i : I) {K O : Set (E d)} (hK : IsCompact K)
    (hk : K ⊆ (P.chart i).e.target) (hO : IsCompact O) (ho : O ⊆ D) :
    ∃ B : Set (E d × E d), IsCompact B ∧ B ⊆ A.nativeDomain i ∧
      ∀ x ∈ O, ∀ w : E d × E d, w.1 ∈ K → P.physical i w ∈ A.tube {x} → w ∈ B := by
  let Z := {u : Base D | u.val.2 ∈ O} ∩ A.base ⁻¹' ((P.chart i).e.symm '' K)
  have hc : IsCompact Z := (base_compact hO ho).inter_right
    ((hK.image_of_continuousOn ((P.chart i).e.continuousOn_symm.mono hk)).isClosed.preimage
      A.continuous)
  have hz (u : Base D) (hu : u ∈ Z) : A.base u ∈ (P.chart i).e.source := by
    obtain ⟨q,hq,hq'⟩ := hu.2
    exact hq' ▸ (P.chart i).e.map_target (hk hq)
  refine ⟨(P.read i ∘ A.phase) '' Z,hc.image_of_continuousOn
    (fun _ hu => (A.read_continuous (hz _ hu)).continuousWithinAt),?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨P.read_maps i (hz _ hu),u,(P.read_back i (hz _ hu)).symm⟩
  intro x hx w hw hh
  obtain ⟨u,hu,he⟩ := hh
  have hm : w ∈ P.product i := ⟨hk hw,mem_univ _⟩
  refine ⟨u,⟨?_,w.1,hw,?_⟩,?_⟩
  · change u.val.2 ∈ O
    rw [show u.val.2 = x from hu]
    exact hx
  · rw [base,he]; exact (P.base i _ (hk hw) w.2).symm
  rw [Function.comp_apply,he,P.physical_back i hm]

end BerryTabor.Canonical.Unity.ActionCoordinates
