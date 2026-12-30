module

public import BerryTabor.ScalarClassical

@[expose] public section


/-! # Smooth physical tests as compact coordinate amplitudes -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)

namespace VolumeChart
variable (A : VolumeChart m d) (K : Set M) (hK : IsCompact K)
    (hi : K ⊆ A.e.source) {u : M → ℂ}

def push (u : M → ℂ) (x : E d) := (A.w x : ℂ) * u (A.e.symm x)

omit [BorelSpace M] in
include hK hi in
theorem push_support (hu : tsupport u ⊆ K) : tsupport (A.push u) ⊆ A.e '' K := by
  apply closure_minimal _ (hK.image_of_continuousOn (A.e.continuousOn.mono hi)).isClosed
  intro x hx
  have hw : x ∈ A.e.target := by
    by_contra hn
    exact hx (by simp [push,A.outside _ hn])
  exact ⟨A.e.symm x,hu (subset_tsupport _ (right_ne_zero_of_mul hx)),A.e.right_inv hw⟩

omit [BorelSpace M] in
include hK hi in
theorem push_smooth (hu : tsupport u ⊆ K) (hs : ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,ℂ) ∞ u) :
    ContDiff ℝ ∞ (A.push u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (A.push u)
  · obtain ⟨z,hz,rfl⟩ := A.push_support K hK hi hu hx
    have hv := A.e.map_source (hi hz)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffAt _ (A.regular _ hv)).mul
      ((hs _).comp _ (A.back _ hv)).contDiffAt
  exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hx)

omit [BorelSpace M] in
include hK hi in
theorem push_amp (hu : tsupport u ⊆ K) (hs : ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,ℂ) ∞ u) :
    ∃ a : Amp d, (a : E d → ℂ) = A.push u ∧ tsupport (a : E d → ℂ) ⊆ A.e '' K := by
  have ht := A.push_support K hK hi hu
  have hc : HasCompactSupport (A.push u) :=
    (hK.image_of_continuousOn (A.e.continuousOn.mono hi)).of_isClosed_subset (isClosed_tsupport _) ht
  exact ⟨hc.toSchwartzMap (A.push_smooth K hK hi hu hs),rfl,ht⟩

end VolumeChart

namespace CotangentAtlas
variable (P : CotangentAtlas m d X I) (i : I) {u : M → ℂ} {a : Amp d}

theorem insert_push (hu : tsupport u ⊆ (P.chart i).e.source)
    (ha : (a : E d → ℂ) = (P.chart i).push u) :
    ⇑((P.raw i).insert (a.toLp 2)) =ᵐ[m] u := by
  let A := P.chart i
  filter_upwards [(P.raw i).insert_apply (a.toLp 2),
    (P.raw i).inverse.ae_local (a.coeFn_toLp (p := 2) (by norm_num) (μ := volume))] with x hx h
  rw [hx]
  by_cases ht : x ∈ A.e.source
  · have hn : (P.raw i).inverse.amplitude x ≠ 0 := by
      change A.wInv x ≠ 0
      rw [A.inv_mem ht]
      exact inv_ne_zero (A.positive _ (A.e.map_source ht)).ne'
    rw [h hn]
    change (↑(1:ℝ):ℂ) * ((A.wInv x : ℂ) * a (A.e x)) = _
    rw [ha]
    change (↑(1:ℝ):ℂ) * ((A.wInv x : ℂ) * A.push u (A.e x)) = _
    rw [VolumeChart.push,A.inv_mem ht,A.e.left_inv ht,Complex.ofReal_one,one_mul,
      Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr
        (A.positive _ (A.e.map_source ht)).ne')]
  have hz : u x = 0 := by_contra fun hn => ht (hu (subset_tsupport _ hn))
  have he : (P.raw i).inverse.amplitude x = 0 := by
    change A.wInv x = 0
    exact indicator_of_notMem ht (fun y => (A.w (A.e y))⁻¹)
  simp [hz,he]

end CotangentAtlas
end BerryTabor.Canonical.Unity
