module

public import BerryTabor.UnityRack

@[expose] public section


/-! # A common physical square partition indexed by a finite ordinal -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

namespace Rack
variable {P : CotangentAtlas m d X I} [Fintype J] (R : Rack P J)


def reindex {K : Type} [Fintype K] (e : K ≃ J) : Rack P K where
  cover := {
    label := R.cover.label ∘ e
    U := R.cover.U ∘ e
    opened := fun k => R.cover.opened (e k)
    covers := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (R.cover.covers hx)
      exact mem_iUnion.mpr ⟨e.symm j,by simpa using hj⟩
    inside := fun k => R.cover.inside (e k)
    meets := fun k l => R.cover.meets (e k) (e l) }
  pair := {
    test := R.pair.test ∘ e
    collar := R.pair.collar ∘ e
    sum := fun x => (e.sum_comp (fun j => (R.pair.test j).val x ^ 2)).trans (R.pair.sum x)
    smooth := fun k => R.pair.smooth (e k)
    supported := fun k => R.pair.supported (e k)
    larger := fun k => R.pair.larger (e k)
    inside := fun k => R.pair.inside (e k)
    one := fun k => R.pair.one (e k) }
  guard := R.guard ∘ e
  smooth := fun k => R.smooth (e k)
  supported := fun k => R.supported (e k)
  one := fun k => R.one (e k)

end Rack

theorem CotangentAtlas.finite_rack [CompactSpace M] [BorelSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E d) ∞ M] (P : CotangentAtlas m d X I) :
    ∃ n : ℕ, Nonempty (Rack P (Fin n)) := by
  obtain ⟨s,⟨R⟩⟩ := P.exists_rack
  exact ⟨_,⟨R.reindex (Fintype.equivFin s).symm⟩⟩

end BerryTabor.Canonical.Unity
