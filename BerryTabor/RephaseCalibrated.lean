module

public import BerryTabor.RephaseDeck

@[expose] public section


/-! # Cancellation of the normalized factors at calibrated sites -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Rephase
open MeasureTheory Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Unity
open PhaseBridge (jac)
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive} {L R : Site c S}
    (T : Connection L R)

theorem determinant {q p : E d × E d → E d} {a : E d × E d} {t : ℝ}
    (G : Generator q p a t) : 0 < |(jac q p t a).det| := by
  rw [mixed_axis_det]
  exact abs_pos.mpr (invertible_det (Inertia.axis_injective G))

theorem left_half {x : E d × E d} (hx : x ∈ L.chart.piece.source) :
    L.chart.piece.half (L.proj x) = halfFactor L.q L.p L.t x := by
  rw [L.chart.piece.normalization _ (L.inverse hx).1,(L.inverse hx).2]

theorem factor_ne {x : E d × E d} (hx : x ∈ L.chart.piece.source) :
    L.factor (L.proj x) ≠ 0 := by
  have ht := L.G.pos
  have hj : 0 < |(jac L.q L.p L.t x).det| :=
    determinant (PhaseBridge.recenterAt L.G (L.inverse hx).1 (L.inverse hx).2)
  rw [Site.factor,left_half hx,halfFactor]
  exact mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos ht d)).ne'))
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (mul_pos (pow_pos ht d) hj)).ne'))

theorem calibrated_factor {x : E d × E d} (hx : L.both R x) :
    (c.lift.holonomy hx.2.choose : ℂ)⁻¹ *
        factor L.q L.p R.q R.p T.F R.t L.t (half T.F) x * R.factor (R.proj x) =
      L.factor (L.proj x) := by
  let P := T.pair x hx
  have he : (c.lift.holonomy hx.2.choose : ℂ)⁻¹ *
      (signatureFactor L.q L.p R.q R.p R.t L.t x : ℂ) * (R.unit : ℂ) = (L.unit : ℂ) :=
    unit_cancel P
  have hr : R.chart.piece.half (R.proj x) = halfFactor R.q R.p R.t x :=
    P.right_half.self_of_nhds
  have hj : 0 < |(jac L.q L.p L.t x).det| := determinant P.left
  have hk : 0 < |(jac R.q R.p R.t x).det| := determinant P.lifted
  have hf : 0 < |(fderiv ℝ T.F (L.q x)).det| :=
    abs_pos.mpr (invertible_det (T.change x hx).regular.self_of_nhds)
  have hc : magnitude L.q L.p R.q R.p T.F R.t L.t x *
      Real.sqrt |(fderiv ℝ T.F (L.q x)).det| *
      (Real.sqrt (R.t ^ d) * R.chart.piece.half (R.proj x)) =
      Real.sqrt (L.t ^ d) * L.chart.piece.half (L.proj x) := by
    rw [hr,left_half hx.1]
    exact scalar_cancel hf hj hk (pow_pos R.G.pos d) (pow_pos L.G.pos d)
  have hm := congrArg Complex.ofReal hc
  simp only [Complex.ofReal_mul] at hm
  rw [factor,half,Site.factor,Site.factor]
  calc
    _ = ((c.lift.holonomy hx.2.choose : ℂ)⁻¹ *
          (signatureFactor L.q L.p R.q R.p R.t L.t x : ℂ) * (R.unit : ℂ)) *
        ((magnitude L.q L.p R.q R.p T.F R.t L.t x : ℂ) *
          (Real.sqrt |(fderiv ℝ T.F (L.q x)).det| : ℂ) *
          ((Real.sqrt (R.t ^ d) : ℂ) * (R.chart.piece.half (R.proj x) : ℂ))) := by ac_rfl
    _ = _ := by rw [he,hm,mul_assoc]

theorem same_shift {x y : E d × E d} (hx : L.both R x) (hy : L.both R y) :
    hx.2.choose = hy.2.choose :=
  L.meets_unique R ⟨x,hx.1,hx.2.choose_spec⟩ ⟨y,hy.1,hy.2.choose_spec⟩

end BerryTabor.Canonical.Transport.Rephase
