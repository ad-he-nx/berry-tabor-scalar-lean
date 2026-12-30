module

public import BerryTabor.UnityDomain

@[expose] public section


/-!
# Uncut physical plane tests

The local operator data can be specified in the original configuration
charts, without the partition. They use extension by zero of inverse
half-densities. For amplitudes supported where a collar is one, this
coincides with the source insertion used by the oscillatory construction.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

open Calibration Maslov Maslov.Geometry IntegralActions
open Rare.Box (Label)
open scoped RealInnerProductSpace
variable {P : CotangentAtlas m d X I} {D : Set (E d)}


variable [BorelSpace M]

def CotangentAtlas.raw (P : CotangentAtlas m d X I) (i : I) : Source m d X where
  inverse := (P.chart i).inverse
  cut := ⟨fun _ => 1,measurable_const,fun _ => by simp⟩
  physical := P.physical i

namespace Rack
variable [Fintype J] (R : Rack P J)

def openUnit (i : J) : Set (E d) :=
  (R.chart i).e.target ∩ (R.chart i).e.symm ⁻¹' interior {u | (R.pair.collar i).val u = 1}

omit [BorelSpace M] in
theorem openUnit_open (i : J) : IsOpen (R.openUnit i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem ((R.chart i).e.open_target.mem_nhds hx.1)
    (((R.chart i).e.continuousAt_symm hx.1).preimage_mem_nhds
      (isOpen_interior.mem_nhds hx.2))

omit [BorelSpace M] in
theorem openUnit_contains {u : M} {i : J} (h : (R.pair.test i).val u ≠ 0) :
    (R.chart i).e u ∈ R.openUnit i := by
  have hs := R.member ((R.test i).member h)
  refine ⟨(R.chart i).e.map_source hs,?_⟩
  rw [mem_preimage,(R.chart i).e.left_inv hs]
  exact mem_interior_iff_mem_nhds.mpr (R.pair.one i _ (subset_closure h))

theorem collar_insert {i : J} {v : E d → ℂ} (hv : MemLp v 2 volume)
    (hs : Function.support v ⊆ R.openUnit i) :
    (R.collar i).source.insert (hv.toLp v) = (P.raw (R.cover.label i)).insert (hv.toLp v) := by
  apply Lp.ext
  filter_upwards [(R.collar i).place_ae hv,(P.raw (R.cover.label i)).insert_apply (hv.toLp v),
    (R.chart i).inverse.ae_local hv.coeFn_toLp] with u ha hb hc
  rw [ha,hb]
  change ((R.pair.collar i).val u : ℂ) * (((R.chart i).wInv u : ℂ) * v ((R.chart i).e u)) =
    ((1:ℝ):ℂ) * (((R.chart i).wInv u : ℂ) * hv.toLp v ((R.chart i).e u))
  by_cases hu : u ∈ (R.chart i).e.source
  · have hn : (R.chart i).wInv u ≠ 0 := by
      rw [(R.chart i).inv_mem hu]
      exact inv_ne_zero ((R.chart i).positive _ ((R.chart i).e.map_source hu)).ne'
    rw [show hv.toLp v ((R.chart i).e u) = v ((R.chart i).e u) from hc hn]
    by_cases hz : v ((R.chart i).e u) = 0
    · simp [hz]
    have he := (hs hz).2
    rw [mem_preimage,(R.chart i).e.left_inv hu] at he
    rw [show (R.pair.collar i).val u = 1 from
      (show u ∈ {y | (R.pair.collar i).val y = 1} from interior_subset he)]
  simp [VolumeChart.wInv,hu]

theorem collar_packet {i : J} (L : Plane.Spatial d)
    (hs : ∀ h x ξ, L.val (h,x,ξ) ≠ 0 → x ∈ R.openUnit i) (h : ℝ) (s : E d) :
    (R.collar i).source.insert (L.packet h s) = (P.raw (R.cover.label i)).insert (L.packet h s) :=
  R.collar_insert (L.mem h s) (fun x hx => hs h x (h • s) (left_ne_zero_of_mul hx))

end Rack
end BerryTabor.Canonical.Unity
