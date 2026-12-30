module

public import BerryTabor.MatchingLocalFourierWindows

@[expose] public section


/-! # Refining configuration cutoffs while retaining the same cotangent coordinates -/

noncomputable section
namespace BerryTabor.Toroidal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

local instance instRefineCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instRefineProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {M X : Type} [MeasurableSpace M] [MeasurableSpace X] {m : Measure M}
    {π : X → M} {μ : Measure X} {d : ℕ} {J K : Type} [Fintype J] [Fintype K]

namespace BasePartition

structure Coordinates (C : BasePartition m J d) where
  coord : J → M → Angle d
  measurable : ∀ i, Measurable (coord i)
  inverse : ∀ i t, t ∈ (C.chart i).domain → coord i ((C.chart i).fromChart t) = t

namespace Coordinates

variable {C : BasePartition m J d} (D : C.Coordinates) (B : Windows d K)

def cut (i : J) (j : K) : SquareCut M where
  val x := (B.cut j).val (D.coord i x) * (C.chart i).χ.val x
  measurable := ((B.cut j).measurable.comp (D.measurable i)).mul (C.chart i).χ.measurable
  bound x := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((B.cut j).bound _)).trans ((C.chart i).χ.bound x)

def refine : BasePartition m (J × K) d where
  chart l := {C.chart l.1 with
    χ := D.cut B l.1 l.2
    outside := by intro x hx; simp only [cut,(C.chart l.1).outside x hx,mul_zero]}
  square x := by
    rw [Fintype.sum_prod_type]
    simpa only [cut,mul_pow,← Finset.sum_mul,B.square,one_mul] using C.square x

theorem localCut (i : J) (j : K) (t : Angle d) :
    ((D.refine B).chart (i,j)).localCut.val t = (B.cut j).val t * (C.chart i).localCut.val t := by
  by_cases ht : t ∈ (C.chart i).domain
  · simp only [refine,BaseChannel.localCut,indicator_of_mem ht,cut,Function.comp_apply,
      D.inverse i t ht]
  simp only [refine,BaseChannel.localCut,indicator_of_notMem ht,mul_zero]

theorem channel (i : J) (j : K) (u : Lp ℂ 2 m) :
    (D.refine B).frame.channel (i,j) u =
      (B.cut j).op volume (C.frame.channel i u) := by
  change (((D.refine B).chart (i,j)).localCut.op volume ((C.chart i).pull u)) =
    (B.cut j).op volume ((C.chart i).channel u)
  apply Lp.ext
  filter_upwards [((D.refine B).chart (i,j)).localCut.op_apply ((C.chart i).pull u),
    (B.cut j).op_apply ((C.chart i).channel u),
    (C.chart i).localCut.op_apply ((C.chart i).pull u)] with t h₁ h₂ h₃
  rw [h₁,h₂,D.localCut,BaseChannel.channel,ContinuousLinearMap.comp_apply,h₃,
    Complex.ofReal_mul,mul_assoc]

def refineAtlas (A : Atlas C π μ) : Atlas (D.refine B) π μ where
  measurable := A.measurable
  chart l := {A.chart l.1 with}
  cover l := A.cover l.1

end Coordinates
end BasePartition
end BerryTabor.Toroidal
