module

public import BerryTabor.RephaseNativeDomain

@[expose] public section


/-!
# A single smooth action map on the native compact region

The extension agrees in neighbourhoods, so all action derivatives can
be used in local finite-jet formulas. There is no global action chart
assumed on the whole phase space.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)} (A : ActionCoordinates P D)

theorem extension [T2Space M] (i : I) {K O : Set (E d)} (hK : IsCompact K)
    (hk : K ⊆ (P.chart i).e.target) (hO : IsCompact O) (ho : O ⊆ D) :
    ∃ B : Set (E d × E d), IsCompact B ∧
      ∃ α : E d × E d → E d, ContDiff ℝ ∞ α ∧
        ∀ x ∈ O, ∀ w : E d × E d, w.1 ∈ K → P.physical i w ∈ A.tube {x} →
          w ∈ B ∧ α w = x ∧ ∀ᶠ u in 𝓝 w, P.physical i u ∈ A.tube {α u} := by
  obtain ⟨B,hB,hs,h⟩ := A.native_compact i hK hk hO ho
  obtain ⟨χ,hχ,_,hs',h1⟩ := Critical.smooth_mask hB
    (fun _ hw => (A.native_open i).mem_nhds (hs hw))
  refine ⟨B,hB,fun w => χ w • A.nativeAction i w,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro w
    by_cases hw : w ∈ tsupport χ
    · exact hχ.contDiffAt.smul (A.inverse_native (hs' hw)).1
    apply (contDiffAt_const (c := (0 : E d))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with y hy
    rw [show χ y = 0 from hy,zero_smul]
  intro x hx w hw hh
  have hb := h x hx w hw hh
  refine ⟨hb,?_,?_⟩
  · obtain ⟨u,hu,he⟩ := hh
    change χ w • A.nativeAction i w = x
    rw [show χ w = 1 from (h1 _ hb).eq_of_nhds,one_smul,nativeAction,← he,coords_phase]
    exact hu
  filter_upwards [h1 _ hb,(A.inverse_native (hs hb)).2] with z hz ht
  rwa [show χ z = 1 from hz,one_smul]

end BerryTabor.Canonical.Unity.ActionCoordinates
