module

public import BerryTabor.UnityExtend

@[expose] public section


/-! # Physical channel weights and their joint compact supports -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

namespace Rack
variable {P : CotangentAtlas m d X I} [Fintype J] (R : Rack P J)


structure Cut (i : J) where
  cut : SquareCut M
  smooth : ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ) ∞ cut.val
  support : tsupport cut.val ⊆ R.cover.U i

def test (i : J) : R.Cut i := ⟨R.pair.test i,R.pair.smooth i,R.pair.supported i⟩
def collar (i : J) : R.Cut i := ⟨R.pair.collar i,R.pair.larger i,R.pair.inside i⟩
def outer (i : J) : R.Cut i := ⟨R.guard i,R.smooth i,R.supported i⟩

namespace Cut

variable {R} {i j : J} (C : R.Cut i) (D : R.Cut j)

theorem member {u : M} (h : C.cut.val u ≠ 0) : u ∈ R.cover.U i := C.support (subset_closure h)

variable [BorelSpace M]

def channel : BaseChannel m (volume : Measure (E d)) where
  toHalfDensityMap := (R.chart i).forward
  domain_measurable := (R.chart i).e.open_target.measurableSet
  χ := C.cut
  outside := fun _ h => by
    by_contra hn
    exact h (R.member (C.member hn))

def source : Source m d X where
  inverse := (R.chart i).inverse
  cut := C.cut
  physical := P.physical (R.cover.label i)

def weight : E d → ℂ := D.source.weight C.channel

theorem formula (x : E d) :
    C.weight D x =
      (((R.chart i).w x * C.cut.val ((R.chart i).e.symm x) : ℝ) : ℂ) *
        ((D.cut.val ((R.chart i).e.symm x) : ℂ) *
          ((R.chart j).wInv ((R.chart i).e.symm x) : ℂ)) := rfl

theorem support_joint :
    Function.support (C.weight D) ⊆
      (R.chart i).e '' (tsupport C.cut.val ∩ tsupport D.cut.val) := by
  intro x hx
  change C.weight D x ≠ 0 at hx
  rw [C.formula] at hx
  have ht : x ∈ (R.chart i).e.target := by
    by_contra hn
    exact hx (by rw [(R.chart i).outside x hn]; simp)
  have hc : C.cut.val ((R.chart i).e.symm x) ≠ 0 := by
    intro hn
    exact hx (by rw [hn]; simp)
  have hd : D.cut.val ((R.chart i).e.symm x) ≠ 0 := by
    intro hn
    exact hx (by rw [hn]; simp)
  exact ⟨_,⟨subset_closure hc,subset_closure hd⟩,(R.chart i).e.right_inv ht⟩

variable [CompactSpace M]

omit [BorelSpace M] in
theorem compact_joint :
    IsCompact ((R.chart i).e '' (tsupport C.cut.val ∩ tsupport D.cut.val)) :=
  ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
    ((R.chart i).e.continuousOn.mono (fun _ hx => R.member (C.support hx.1)))

theorem joint : tsupport (C.weight D) ⊆
    (R.chart i).e '' (tsupport C.cut.val ∩ tsupport D.cut.val) :=
  closure_minimal (C.support_joint D) (C.compact_joint D).isClosed

theorem compact : HasCompactSupport (C.weight D) :=
  (C.compact_joint D).of_isClosed_subset (isClosed_tsupport _) (C.joint D)

theorem position {x : E d} (hx : x ∈ tsupport (C.weight D)) :
    x ∈ (R.chart i).e.target ∧
      (R.chart i).e.symm x ∈ R.cover.U i ∩ R.cover.U j := by
  obtain ⟨u,hu,rfl⟩ := C.joint D hx
  have ha := C.support hu.1
  have hb := D.support hu.2
  rw [(R.chart i).e.left_inv (R.member ha)]
  exact ⟨(R.chart i).e.map_source (R.member ha),ha,hb⟩

end Cut
end Rack
end BerryTabor.Canonical.Unity
