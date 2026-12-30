module

public import BerryTabor.UnityJacobian
public import BerryTabor.UnityStar

@[expose] public section


/-!
# Phase coordinates and three nested physical cutoffs

Use ordinary cotangent coordinates over a smooth configuration atlas.
The smallest cutoffs measure the physical scalar product. A first collar
localizes the inserted columns. A second collar makes local measurements
of those columns exact.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}


structure CotangentAtlas (m : Measure M) (d : ℕ) [ChartedSpace (E d) M]
    (X I : Type) where
  chart : I → VolumeChart m d
  cover : ∀ u, ∃ i, u ∈ (chart i).e.source
  project : X → M
  physical : I → E d × E d → X
  momentum : I → X → E d
  base : ∀ i x, x ∈ (chart i).e.target → ∀ ξ,
    project (physical i (x,ξ)) = (chart i).e.symm x
  mom : ∀ i x, x ∈ (chart i).e.target → ∀ ξ,
    momentum i (physical i (x,ξ)) = ξ
  inverse : ∀ i z, project z ∈ (chart i).e.source →
    physical i ((chart i).e (project z), momentum i z) = z
  covariant : ∀ i j x, x ∈ ((chart i).into (chart j)).source → ∀ ξ,
    physical i (x,covector ((chart i).into (chart j)) x ξ) =
      physical j ((chart i).into (chart j) x,ξ)

structure Rack (P : CotangentAtlas m d X I) (J : Type) [Fintype J] where
  cover : StarCover (fun i => (P.chart i).e.source) J
  pair : FourierLocal.Nested (d := d) cover.U
  guard : J → SquareCut M
  smooth : ∀ i, ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ) ∞ (guard i).val
  supported : ∀ i, tsupport (guard i).val ⊆ cover.U i
  one : ∀ i u, u ∈ tsupport (pair.collar i).val → (guard i).val u = 1

namespace CotangentAtlas
variable [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E d) ∞ M]

theorem exists_rack (P : CotangentAtlas m d X I) :
    ∃ t : Finset M, Nonempty (Rack P t) := by
  obtain ⟨t,⟨C⟩⟩ := StarCover.exists_star (fun i => (P.chart i).e.source)
    (fun i => (P.chart i).e.open_source) P.cover
  obtain ⟨N⟩ := FourierLocal.nested_exists (d := d) C.U C.opened C.covers
  choose ψ hψ hψ' hψ'' using fun i =>
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E d) (n := ⊤)
      (C.opened i).isClosed_compl (isClosed_tsupport (N.collar i).val)
      (disjoint_left.mpr fun _ h h' => h (N.inside i h'))
  refine ⟨t,⟨{ cover := C
               pair := N
               guard := fun i => ⟨ψ i,(ψ i).contMDiff.continuous.measurable, fun x => by
                 rw [abs_of_nonneg (hψ'' i x).1]; exact (hψ'' i x).2⟩
               smooth := fun i => (ψ i).contMDiff
               supported := ?_
               one := ?_ }⟩⟩
  · intro i x hx
    by_contra he
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (show (ψ i : M → ℝ) =ᶠ[𝓝 x] 0 from (hψ i).filter_mono
        (nhds_le_nhdsSet (show x ∈ (C.U i)ᶜ from he))) hx
  · intro i x hx
    have he : (ψ i : M → ℝ) =ᶠ[𝓝 x] 1 := (hψ' i).filter_mono (nhds_le_nhdsSet hx)
    exact he.eq_of_nhds

end CotangentAtlas
end BerryTabor.Canonical.Unity
