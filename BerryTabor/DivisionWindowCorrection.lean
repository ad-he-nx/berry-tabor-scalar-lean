module

public import BerryTabor.DivisionCharacters

@[expose] public section


/-! # Combining the two bounded L² remainders -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m}

def restore (A : Coordinate m π μ d) (f g : SquareCut (Angle d))
    (R : Vec d →L[ℂ] Lp ℂ 2 m) (S : Vec d →L[ℂ] Vec d) :=
  R + (A.channelOp g).adjoint.comp (S.comp (f.op volume))

theorem restore_bound {R : Vec d →L[ℂ] Lp ℂ 2 m} {S : Vec d →L[ℂ] Vec d}
    {B C : ℝ} (hr : ‖R‖ ≤ h*B) (hs : ‖S‖ ≤ h*C) :
    ‖A.restore f g R S‖ ≤ h * (B + ‖(A.channelOp g).adjoint‖ * C * ‖f.op volume‖) := by
  let G := (A.channelOp g).adjoint
  unfold restore
  refine (norm_add_le _ _).trans ((add_le_add hr ((G.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left ((S.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _)))).trans_eq ?_)
  unfold G
  ring

theorem restore_apply {R : Vec d →L[ℂ] Lp ℂ 2 m} {S : Vec d →L[ℂ] Vec d}
    (n : Label d) {u : Lp ℂ 2 m}
    (hr : u - (A.channelOp g).adjoint (A.pull u) = R (mFourierBasis n))
    (hs : (A.channelOp g).adjoint (A.pull u) =
      (A.channelOp g).adjoint (left a h (plane f n)) +
      (A.channelOp g).adjoint (S (plane f n))) :

    u = (A.channelOp g).adjoint (left a h (plane f n)) + A.restore f g R S (mFourierBasis n) := by
  rw [restore,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← hr,hs,plane]
  abel

end BerryTabor.Toroidal.FourierLocal.Coordinate
