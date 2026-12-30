module

public import BerryTabor.ConcentrationHarmonicRegular
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-!
# Derivatives of angle Fourier coefficients

The support and joint smoothness on the Euclidean lift yield a
uniform integrable bound at each order. Differentiating under the
integral transports the angular decay estimates to all action jets.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]

def coeff (f : X → Angle d → Y) (k : lattice d) (x : X) := avg (f x) k

namespace Regular

variable {f : X → Angle d → Y}

theorem differentiates (hf : Regular f) (k : lattice d) (x : X) :
    HasFDerivAt (coeff f k) (coeff (action f) k x) x := by
  let c := mFourier (-label k)
  let F (x : X) (t : Angle d) := c t • f x t
  let G (x : X) (t : Angle d) := c t • action f x t
  have hc (y) : Continuous (F y) := c.continuous.smul (hf.angular y)
  have hg (y) : Continuous (G y) := c.continuous.smul (hf.action_reg.angular y)
  obtain ⟨B,hB,hb⟩ := hf.action_reg.bound
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G)
    (bound := fun _ => B) (μ := volume) (s := univ) univ_mem
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg x).aestronglyMeasurable ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun t y _ => ?_
    rw [show G y t = c t • action f y t from rfl,norm_smul,unit_norm,one_mul]
    exact hb y t
  exact Eventually.of_forall fun t y _ =>
    (((hf.action_smooth t).differentiable (by simp) y).hasFDerivAt).const_smul (c t)

theorem deriv_eq (hf : Regular f) (k : lattice d) :
    fderiv ℝ (coeff f k) = coeff (action f) k :=
  funext fun x => (hf.differentiates k x).fderiv

theorem finite_smooth (hf : Regular f) (k : lattice d) (n : ℕ) :
    ContDiff ℝ n (coeff f k) := by
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (coeff f k) from fun x =>
      (hf.differentiates k x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hf.differentiates k x).differentiableAt,by simp,?_⟩
    rw [hf.deriv_eq]
    exact ih hf.action_reg

theorem coeff_smooth (hf : Regular f) (k : lattice d) :
    ContDiff ℝ ∞ (coeff f k) :=
  contDiff_infty.mpr (hf.finite_smooth k)

theorem decay (hf : Regular f) (n N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (k : lattice d),
      ‖iteratedFDeriv ℝ n (coeff f k) x‖ * (1+‖k‖)^N ≤ C := by
  induction n generalizing Y with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact hf.avg_bound N
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := ih hf.action_reg
    refine ⟨C,hC,fun x k => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,hf.deriv_eq]
    exact hb x k

end Regular
end BerryTabor.Toroidal.Angular
