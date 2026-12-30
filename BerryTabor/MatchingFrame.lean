module

public import BerryTabor.MatchingRescale

@[expose] public section


/-!
# Oriented physical action cubes

Translate, optionally reverse, and dilate the coordinates.
A simultaneous reflection suffices for either derivative sign.
-/

noncomputable section

namespace BerryTabor.Batch

open Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)

/-- A physical cube with a normalized coordinate system. The common side
length is kept separate so that the same mesh h/L applies in every cube. -/
structure Frame (d : ℕ) where
  lo : Point d
  rev : Bool

namespace Frame

variable {d : ℕ} (F : Frame d) {L : ℝ}

def chart (L : ℝ) (y : Point d) : Point d :=
  fun j => F.lo j + L * (if F.rev then 1 - y j else y j)

def locate (L : ℝ) (x : Point d) : Point d :=
  fun i => if F.rev then 1 - (x i - F.lo i) / L else (x i - F.lo i) / L

theorem chart_smooth (L : ℝ) : ContDiff ℝ ∞ (F.chart L) := by
  apply contDiff_pi.mpr
  intro i
  simp only [chart]
  split <;> fun_prop

theorem locate_smooth (L : ℝ) : ContDiff ℝ ∞ (F.locate L) := by
  apply contDiff_pi.mpr
  intro i
  simp only [locate]
  split <;> fun_prop

theorem chart_locate (hL : 0 < L) (x : Point d) : F.chart L (F.locate L x) = x := by
  ext i
  simp only [chart,locate]
  split <;> field_simp <;> ring

theorem locate_chart (hL : 0 < L) (y : Point d) : F.locate L (F.chart L y) = y := by
  ext i
  simp only [chart,locate]
  split <;> field_simp <;> ring

def homeo (hL : 0 < L) : Point d ≃ₜ Point d where
  toFun := F.chart L
  invFun := F.locate L
  left_inv := F.locate_chart hL
  right_inv := F.chart_locate hL
  continuous_toFun := (F.chart_smooth L).continuous
  continuous_invFun := (F.locate_smooth L).continuous

theorem chart_inside (hL : 0 < L) {y : Point d} (hy : y ∈ core 0 1) :
    F.chart L y ∈ core F.lo L := by
  constructor <;> intro i <;>
    have h₀ : 0 ≤ y i := hy.1 _ <;>
    have h₁ : y i ≤ 1 := by simpa [Rare.Box.shift] using hy.2 i
  all_goals
    simp only [chart,Rare.Box.shift]
    split <;> nlinarith

theorem locate_inside (hL : 0 < L) {x : Point d} (hx : x ∈ core F.lo L) :
    F.locate L x ∈ core 0 1 := by
  have h (i : Fin d) : (x i - F.lo i) / L ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hx.1 i)) hL.le,
      (div_le_iff₀ hL).mpr (by
        have hh := hx.2 i
        simp only [Rare.Box.shift] at hh
        linarith)⟩
  constructor <;> intro i <;>
    simp only [locate,Rare.Box.shift,Pi.zero_apply,zero_add] <;>
    split <;> linarith [(h i).1,(h i).2]

theorem chart_preimage (hL : 0 < L) : F.chart L ⁻¹' core F.lo L = core 0 1 := by
  ext y
  refine ⟨fun hy => ?_,fun hy => F.chart_inside hL hy⟩
  simpa only [locate_chart F hL] using F.locate_inside hL hy

theorem locate_preimage (hL : 0 < L) : F.locate L ⁻¹' core 0 1 = core F.lo L := by
  ext x
  refine ⟨fun hx => ?_,fun hx => F.locate_inside hL hx⟩
  simpa only [chart_locate F hL] using F.chart_inside hL hx

end Frame
end BerryTabor.Batch
