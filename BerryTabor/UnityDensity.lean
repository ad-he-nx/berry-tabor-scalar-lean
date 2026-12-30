module

public import BerryTabor.UnityCut

@[expose] public section


/-!
# Smoothness and pointwise values of the transition amplitude
-/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M}
variable {I J : Type}

namespace Rack
variable {P : CotangentAtlas m d X I} [Fintype J] (R : Rack P J)

namespace Cut
variable {R} {i j : J} (C : R.Cut i) (D : R.Cut j) [BorelSpace M]


theorem weight_from {u : M} (hu : u ∈ R.cover.U i ∩ R.cover.U j) :
    C.weight D ((R.chart i).e u) =
      (((R.chart i).w ((R.chart i).e u) / (R.chart j).w ((R.chart j).e u) *
        C.cut.val u * D.cut.val u : ℝ) : ℂ) := by
  rw [C.formula,(R.chart i).e.left_inv (R.member hu.1),(R.chart j).inv_mem (R.member hu.2)]
  push_cast
  ring

theorem half {u : M} (hu : u ∈ R.cover.U i ∩ R.cover.U j)
    (hc : C.cut.val u = 1) (hd : D.cut.val u = 1) (F : R.Extension i j) :
    C.weight D ((R.chart i).e u) =
      (Real.sqrt |(fderiv ℝ F.f ((R.chart i).e u)).det| : ℂ) := by
  have hn := (R.chart i).mem_into (R.chart j) (R.member hu.1) (R.member hu.2)
  have he := (R.chart i).jacobian (R.chart j) hn
  rw [(R.chart i).into_from (R.chart j) (R.member hu.1)] at he
  rw [C.weight_from D hu,hc,hd,mul_one,mul_one,he,(F.agrees u hu).fderiv_eq (𝕜 := ℝ)]

theorem nonzero {u : M} (hu : u ∈ R.cover.U i ∩ R.cover.U j)
    (hc : C.cut.val u ≠ 0) (hd : D.cut.val u ≠ 0) :
    C.weight D ((R.chart i).e u) ≠ 0 := by
  have ha := (R.chart i).positive _ ((R.chart i).e.map_source (R.member hu.1))
  have hb := (R.chart j).positive _ ((R.chart j).e.map_source (R.member hu.2))
  rw [C.weight_from D hu]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (div_pos ha hb).ne' hc) hd)

variable [CompactSpace M]

theorem regular : ContDiff ℝ ∞ (C.weight D) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport (C.weight D)
  · obtain ⟨ht,hu⟩ := C.position D hx
    have ha := (R.chart i).regular _ ht
    have hback := (R.chart i).back _ ht
    have hc := ((C.smooth _).comp x hback).contDiffAt
    have hd := ((D.smooth _).comp x hback).contDiffAt
    have hs := R.member hu.2
    have he := (R.chart j).e.map_source hs
    have hj : ContDiffAt ℝ ∞ ((R.chart j).wInv ∘ (R.chart i).e.symm) x := by
      have hf := ((R.chart j).smooth _ hs).comp x hback
      apply (((R.chart j).regular _ he).comp x hf.contDiffAt).inv
        ((R.chart j).positive _ he).ne' |>.congr_of_eventuallyEq
      filter_upwards [hback.continuousAt.preimage_mem_nhds
        ((R.chart j).e.open_source.mem_nhds hs)] with y hy
      exact (R.chart j).inv_mem hy
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (ha.mul hc)).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hd).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x hj))
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hx)

end Cut
end Rack
end BerryTabor.Canonical.Unity
