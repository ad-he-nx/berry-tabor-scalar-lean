module

public import BerryTabor.UnityAction

@[expose] public section


/-! # The configuration atlas attached to an action map -/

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


namespace Rack.Extension
variable [Fintype J] {R : Rack P J} {i j : J} (F : R.Extension i j)

theorem injective {u : M} (h : u ∈ R.cover.U i ∩ R.cover.U j) :
    Function.Injective (fderiv ℝ F.f ((R.chart i).e u)) := by
  let f := fderiv ℝ F.f ((R.chart i).e u)
  have he : f.det ≠ 0 := by
    have hu := (R.chart i).mem_into (R.chart j) (R.member h.1) (R.member h.2)
    have hj := (R.chart i).jacobian (R.chart j) hu
    have hp := div_pos ((R.chart i).positive _ hu.1)
      ((R.chart j).positive _ ((R.transition i j).map_source hu).1)
    rw [hj] at hp
    intro hz
    unfold f at hz
    rw [(F.agrees u h).fderiv_eq (𝕜 := ℝ)] at hz
    rw [show (fderiv ℝ ((R.chart i).into (R.chart j)) ((R.chart i).e u)).det = 0 from hz,
      abs_zero,Real.sqrt_zero] at hp
    exact (lt_irrefl _ hp)
  exact ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det f.toLinearMap).mpr (isUnit_iff_ne_zero.mpr he))).1

end Rack.Extension

namespace ActionCoordinates
variable (A : ActionCoordinates P D) [Fintype J] (R : Rack P J)
variable {i j : J} {x : Cover D} (F : R.Extension i j)

theorem fiber (h : projectBase x ∈ A.window R i) :
    Function.Injective (fun ξ => P.physical (R.cover.label i) (A.q (R.cover.label i) x.val,ξ)) := by
  rw [A.position]
  have hx := (R.chart i).e.map_source (R.member (A.stays R h))
  exact Function.LeftInverse.injective (g := P.momentum (R.cover.label i))
    (fun ξ => P.mom (R.cover.label i) _ hx ξ)

theorem relation (hi : projectBase x ∈ A.window R i) (hj : projectBase x ∈ A.window R j) :
    Related (A.q (R.cover.label i)) (A.p (R.cover.label i))
      (A.q (R.cover.label j)) (A.p (R.cover.label j)) F.f x.val := by
  have hu := A.stays R hi
  have hv := A.stays R hj
  have hs := (R.chart i).mem_into (R.chart j) (R.member hu) (R.member hv)
  have he := (F.agrees _ ⟨hu,hv⟩).fderiv_eq (𝕜 := ℝ)
  have hp := P.covariant (R.cover.label i) (R.cover.label j) _ hs
    (A.p (R.cover.label j) x.val)
  rw [(R.chart i).into_from (R.chart j) (R.member hu)] at hp
  rw [← A.position,← A.position,A.represents R hj] at hp
  have hz := A.fiber R hi (hp.trans (A.represents R hi).symm)
  constructor
  · rw [A.position,A.position]
    exact F.at_point ⟨hu,hv⟩
  intro v
  rw [← covector_apply,A.position]
  unfold covector
  rw [he]
  rw [A.position] at hz
  exact congrArg (fun w => inner ℝ w v) hz

theorem change (hi : projectBase x ∈ A.window R i) (hj : projectBase x ∈ A.window R j) :
    Change (A.q (R.cover.label i)) (A.p (R.cover.label i))
      (A.q (R.cover.label j)) (A.p (R.cover.label j)) x.val F.f := by
  refine ⟨F.smooth,?_,?_⟩
  · filter_upwards [A.near R hi,A.near R hj] with y hy hy'
    obtain ⟨hm,h₁⟩ := hy
    obtain ⟨_,h₂⟩ := hy'
    have h := F.injective ⟨A.stays R h₁,A.stays R h₂⟩
    rw [← A.position] at h
    exact h
  · filter_upwards [A.near R hi,A.near R hj] with y hy hy'
    obtain ⟨hm,h₁⟩ := hy
    obtain ⟨_,h₂⟩ := hy'
    exact A.relation R F (x := ⟨y,hm⟩) h₁ h₂

def configured [CompactSpace M] [NeZero d] : Configurations D J where
  opened := A.opened
  U := A.window R
  domain := A.domain R
  covers := A.covers R
  q := fun i => A.q (R.cover.label i)
  p := fun i => A.p (R.cover.label i)
  canonical := fun _ _ h => A.canonical _ _ (R.member (A.stays R h))
  periodic := fun _ k x _ => A.periodic _ k x
  change := fun i j _ hi hj => ⟨_,A.change R (R.ext i j) hi hj⟩

end ActionCoordinates
end BerryTabor.Canonical.Unity
