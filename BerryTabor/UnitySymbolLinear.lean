module

public import BerryTabor.UnitySymbolClass

@[expose] public section


/-! # Spatial coordinate derivatives as restrictions of joint derivatives -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}

namespace JointBounds

variable (ha : JointBounds a δ r)


def spatial (d : ℕ) : Rare.Box.Point d →L[ℝ] Left.Data d :=
  ((ContinuousLinearMap.inr ℝ ℝ (PhasePoint d)).comp (ContinuousLinearMap.inl ℝ (E d) (E d))).comp
    (coord d).symm.toContinuousLinearMap

def restrictLinear (d n : ℕ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => spatial d)

def atCoord (h : ℝ) (ξ y : Rare.Box.Point d) : Left.Data d :=
  (h,(coord d).symm y,(coord d).symm ξ)

theorem weight (r : ℝ) (h : ℝ) (ξ y : Rare.Box.Point d) :
    symbolWeight r (coord d (atCoord h ξ y).2.2) = symbolWeight r ξ := by
  unfold atCoord
  exact congrArg (symbolWeight r) ((coord d).apply_symm_apply ξ)

include ha

theorem smooth_coord (h : ℝ) (ξ : Rare.Box.Point d) : ContDiff ℝ ∞ (coordinates a h ξ) :=
  (ha.smooth_slices h).comp ((coord d).symm.contDiff.prodMk contDiff_const)

theorem spatial_eq (n : ℕ) (h : ℝ) (ξ y : Rare.Box.Point d) :
    iteratedFDeriv ℝ n (coordinates a h ξ) y =
      restrictLinear d n (iteratedFDeriv ℝ n (uncurry a) (atCoord h ξ y)) := by
  let z : Left.Data d := (h,0,(coord d).symm ξ)
  have he : coordinates a h ξ = (fun t => uncurry a (t+z)) ∘ spatial d := by
    funext w
    change a h _ = uncurry a ((0,(coord d).symm w,0)+z)
    simp [z]
  have hs : ContDiff ℝ ∞ (fun t => uncurry a (t+z)) :=
    ha.smooth.comp (contDiff_id.add contDiff_const)
  have hy : spatial d y + z = atCoord h ξ y := by
    change (0,(coord d).symm y,0)+z = _
    simp [z,atCoord]
  rw [he,(spatial d).iteratedFDeriv_comp_right hs _ (by simp),iteratedFDeriv_comp_add_right,hy]
  rfl

theorem pure (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 δ, ∀ ξ y,
      ‖iteratedFDeriv ℝ n (coordinates a h ξ) y‖ ≤ C * symbolWeight r ξ := by
  obtain ⟨C,hC,hc⟩ := ha.estimate n
  refine ⟨‖restrictLinear d n‖*C,by positivity,fun h hh ξ y => ?_⟩
  rw [ha.spatial_eq,mul_assoc]
  have hu := hc _ hh (atCoord h ξ y).2
  rw [weight] at hu
  exact ((restrictLinear d n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

end JointBounds
end BerryTabor.Canonical.Unity
