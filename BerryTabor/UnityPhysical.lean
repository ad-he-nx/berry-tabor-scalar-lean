module

public import BerryTabor.UnityConfigured

@[expose] public section


/-!
# Physical sources from the configuration atlas

All transition amplitudes are the actual half-density weights of the
cutoffs in the L² channels. Their normalization and comparison on the
angle chart follow from the volume law and the two collars.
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

namespace ActionCoordinates
variable (A : ActionCoordinates P D) [Fintype J] (R : Rack P J)


theorem collar_one {i : J} {y : Base D} (h : y ∈ A.window R i) :
    (R.collar i).cut.val (A.base y) = 1 :=
  (R.pair.one i _ (subset_closure h)).eq_of_nhds

theorem outer_one {i : J} {y : Base D} (h : y ∈ A.window R i) :
    (R.outer i).cut.val (A.base y) = 1 :=
  R.one i _ (subset_closure (show (R.pair.collar i).val (A.base y) ≠ 0 from
    (A.collar_one R h).trans_ne one_ne_zero))

variable [BorelSpace M]

theorem nonzero {i j : J} {x y : Cover D} (F : R.Extension i j)
    (hi : projectBase x ∈ A.window R i) (hj : projectBase y ∈ A.window R j)
    (he : F.f (A.q (R.cover.label i) x.val) = A.q (R.cover.label j) y.val) :
    (R.outer i).weight (R.collar j) (A.q (R.cover.label i) x.val) ≠ 0 := by
  rw [A.position,A.position] at he
  rw [A.position]
  have hu := A.stays R hi
  have hv := A.stays R hj
  have hm := F.match_eq _ hu _ hv he
  rw [hm] at hu ⊢
  have hc := A.outer_one R hi
  rw [hm] at hc
  exact (R.outer i).nonzero (R.collar j) ⟨hu,hv⟩ (hc.trans_ne one_ne_zero)
    ((A.collar_one R hj).trans_ne one_ne_zero)

def tube (L : Set (E d)) := A.phase '' {y : Base D | y.val.2 ∈ L}

variable [CompactSpace M] [NeZero d]

def sourcesFor (T : Set (E d) → Set X)
    (ht : ∀ L ⊆ D, IsCompact L → A.tube L ⊆ T L) :
    Sources (A.configured R) R.partition T where
  phaseSpace := A.phase
  injective := A.injective
  tubes x L hL hc hx := ht L hL hc ⟨projectBase x,hx,rfl⟩
  src i := (R.collar i).source
  represents _ _ h := A.represents R h
  fiber _ _ h := A.fiber R h
  base i := (R.outer i).channel
  covers i u h := R.one i u (subset_closure h)
  read i j := (R.outer i).measure (R.collar j) (R.ext i j)
  identity i := (R.ext i i).identity rfl
  agrees i j x hi hj := (A.relation R (R.ext i j) hi hj).1
  nonzero i j x y hi hj he := A.nonzero R (R.ext i j) hi hj he
  half i j x hi hj := by
    change (R.outer i).weight (R.collar j) (A.q (R.cover.label i) x.val) =
      (Real.sqrt |(fderiv ℝ (R.ext i j).f (A.q (R.cover.label i) x.val)).det| : ℂ)
    rw [A.position]
    exact (R.outer i).half (R.collar j) ⟨A.stays R hi,A.stays R hj⟩ (A.outer_one R hi)
      (A.collar_one R hj) (R.ext i j)
  move i k := (R.test k).measure (R.collar i) (R.ext k i)
  cocycle i j k _ h := (R.collar i).chain (R.collar j) (R.ext i j) (R.test k)
    (R.ext k i) (R.ext k j) h
  inverse i k := ⟨(R.ext k i).localEquiv,rfl,fun _ h => (R.ext k i).back h,
    (R.ext k i).along (R.test k) (R.collar i)⟩

def sources : Sources (A.configured R) R.partition A.tube :=
  A.sourcesFor R A.tube (fun _ _ _ => Subset.rfl)

end ActionCoordinates
end BerryTabor.Canonical.Unity
