module

public import BerryTabor.RephaseCotangent

@[expose] public section


/-! # Physical coordinates on the quotient of the lifted action domain -/
noncomputable section
namespace BerryTabor.Canonical.Unity.ActionCoordinates
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open Rare.Box (Point)
open scoped ContDiff
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    {P : CotangentAtlas m d X I} {D : Set (E d)} (A : ActionCoordinates P D)

def pair (i : I) (z : E d × E d) := (A.q i z,A.p i z)

theorem read_phase (i : I) (x : Cover D) :
    P.read i (A.phase (projectBase x)) = A.pair i x.val := by
  rw [pair,position,momentum]
  rfl

theorem physical_phase {i : I} {x : Cover D}
    (hi : A.base (projectBase x) ∈ (P.chart i).e.source) :
    P.physical i (A.pair i x.val) = A.phase (projectBase x) := by
  rw [← A.read_phase]
  exact P.read_back i hi

theorem read_continuous {i : I} {u : Base D} (hu : A.base u ∈ (P.chart i).e.source) :
    ContinuousAt (P.read i ∘ A.phase) u := by
  obtain ⟨x,rfl⟩ := projectBase_surjective u
  have hc := A.canonical i x hu
  have hh : ContinuousAt (fun y : Cover D => A.pair i y.val) x :=
    (hc.1.continuousAt.prodMk_nhds hc.2.1.continuousAt).comp continuous_subtype_val.continuousAt
  have he : (P.read i ∘ A.phase) ∘ projectBase = fun y : Cover D => A.pair i y.val :=
    funext (A.read_phase i)
  unfold ContinuousAt Tendsto
  rw [← (projectBase_open A.opened).map_nhds_eq projectBase_continuous.continuousAt,
    Filter.map_map,he]
  change _ ≤ 𝓝 (P.read i (A.phase (projectBase x)))
  rw [A.read_phase]
  exact hh

theorem base_compact {K : Set (E d)} (hk : IsCompact K) (hs : K ⊆ D) :
    IsCompact {y : Base D | y.val.2 ∈ K} := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : (Subtype.val : Base D → _) '' {y : Base D | y.val.2 ∈ K} =
      univ ×ˢ K := by
    ext x
    exact ⟨by rintro ⟨u,hu,rfl⟩; exact ⟨mem_univ _,hu⟩,
      fun hx => ⟨⟨x,mem_univ _,hs hx.2⟩,hx.2,rfl⟩⟩
  rw [he]
  exact isCompact_univ.prod hk

end BerryTabor.Canonical.Unity.ActionCoordinates
