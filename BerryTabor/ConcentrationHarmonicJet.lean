module

public import BerryTabor.ConcentrationHarmonicRule
public import BerryTabor.RapidRule

@[expose] public section


/-!
# Lower-order coefficients using finite Hamiltonian jets

One fixed smooth real angular function at each order may depend on the
action and every partial of the Hamiltonian up through a chosen order.
Smoothness is imposed directly on its Euclidean lift.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol
open Rare.Box (Point Label)
open scoped ContDiff

variable {d k : ℕ}

abbrev Derivatives (d k : ℕ) := ∀ j : Fin (k+1), Space d [×j.val]→L[ℝ] ℝ
abbrev Input (d k : ℕ) := Space d × Derivatives d k

theorem finite_input (d k : ℕ) : FiniteDimensional ℝ (Input d k) := by
  have he (j : ℕ) : FiniteDimensional ℝ (Space d [×j]→L[ℝ] ℝ) := by
    induction j with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ (Space d) ℝ).symm.toLinearEquiv.finiteDimensional
    | succ j ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Space d) ℝ).symm.toLinearEquiv.finiteDimensional
  have : ∀ i : Fin (k+1), FiniteDimensional ℝ (Space d [×i.val]→L[ℝ] ℝ) :=
    fun i => he i.val
  unfold Input Derivatives
  infer_instance

def jet (k : ℕ) (H : Background Unit (Space d)) (j : Unit) (x : Space d) : Input d k :=
  (x,fun i => iteratedFDeriv ℝ i.val (H j) x)

theorem iterated_local (d i : ℕ) :
    Local (fun H : Background Unit (Space d) => fun j => iteratedFDeriv ℝ i (H j)) := by
  induction i with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact Local.input.comp (continuousMultilinearCurryFin0 ℝ (Space d) ℝ).symm.contDiff
  | succ i ih =>
    exact ih.derivative.comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Space d) ℝ).symm.contDiff

theorem jet_local (d k : ℕ) : Local (jet (d := d) k) := by
  constructor
  · intro H H' j x h
    exact Prod.ext rfl (funext fun i => (h.iteratedFDeriv ℝ i.val).eq_of_nhds)
  intro Z Y _ _ _ H hH j
  exact (Cube.Family.constant contDiff_snd).prodMk (Cube.Family.pi fun i =>
    (iterated_local d i.val).family hH j)

structure Prescription (d k : ℕ) where
  lowerOrder : ℕ → Input d k → Angle d → ℝ
  smooth : ∀ i, ContDiff ℝ ∞
    (fun p : Input d k × Point d => lowerOrder i p.1 (project p.2))

namespace Prescription

variable (A : Prescription d k)

def recipe : RapidModes.Recipe d where
  val H i := realParam (A.lowerOrder i) (jet k) H
  rule i := by
    have := finite_input d k
    exact realParam_rule (A.smooth i) (jet_local d k)

theorem hermitian (H : Background Unit (Space d)) (i : ℕ) :
    Toroidal.adj (A.recipe.val H i) = A.recipe.val H i :=
  realParam_hermitian (A.lowerOrder i) (jet k) H

def eval (H : Batch.FunctionSpace d) (i : ℕ) (x : Space d) (t : Angle d) :=
  A.lowerOrder i (jet k (lift H.val) () x) t

theorem recipe_apply (H : Batch.FunctionSpace d) (i : ℕ) :
    A.recipe.val (lift H.val) i = modes (A.eval H i) := by
  funext j x q
  exact rfl

theorem recipe_fourier (H : Batch.FunctionSpace d) (i : ℕ) (x : Space d) (q : lattice d) :
    A.recipe.val (lift H.val) i () x q =
      mFourierCoeff (fun t => (A.eval H i x t : ℂ)) (label q) := by
  rw [A.recipe_apply,modes_apply]

theorem eval_smooth (H : Batch.FunctionSpace d) (i : ℕ) :
    ContDiff ℝ ∞ (fun p : Space d × Point d => A.eval H i p.1 (project p.2)) := by
  have hh : ContDiff ℝ ∞ (lift H.val ()) := H.smooth.comp (coord d).contDiff
  have hj : ContDiff ℝ ∞ (jet k (lift H.val) ()) :=
    contDiff_id.prodMk (contDiff_pi.mpr fun j => hh.iteratedFDeriv_right (by simp))
  exact (A.smooth i).comp ((hj.comp contDiff_fst).prodMk contDiff_snd)

end Prescription
end BerryTabor.Toroidal.Angular
