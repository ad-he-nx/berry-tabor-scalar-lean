module

public import BerryTabor.StationaryDifference

@[expose] public section


/-! # Exact first derivative of the simultaneous stationary flow -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Filter Set Topology
open scoped FourierTransform ContDiff

variable {m : ℕ} (q : Fin m → ℝ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Family
open Morse
variable (A : Family P m) [FiniteDimensional ℝ P]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ P) (τ : P →L[ℝ] ℝ)

def heat : Family P m where
  a := flatten (fun p => lap q (A.bundle p))
  smooth := smooth_lap (a := A.bundle) A.smooth q
  K := A.K
  compact := A.compact
  support p x hx := by
    have hh : ⇑(A.bundle p) =ᶠ[𝓝 x] ⇑(0 : Amp m) := by
      filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact A.support p y hy
    exact (lap_germ q hh).eq_of_nhds.trans (by simp)

theorem at_point (p : P) :
    A.delta q b τ p p =
      ∑ i, (coordinate b i).smulRight ((A.variation (b i)).value q τ p) := by
  simp only [delta,value,A.self]

theorem derivative (p : P) :
    HasFDerivAt (A.value q τ)
      ((∑ i, (coordinate b i).smulRight ((A.variation (b i)).value q τ p)) +
        τ.smulRight ((A.heat q).value q τ p)) p := by
  let g (x : P) := evolve q (A.bundle p) (τ x)
  let r (x : P) := A.value q τ x - g x
  have hr : HasFDerivAt r (A.delta q b τ p p) p := by
    apply slope (A.delta_continuous q b τ p)
    intro x
    rw [show r p = 0 from sub_self _,sub_zero]
    exact A.delta_apply q b τ p x

  have hg : HasFDerivAt g (τ.smulRight ((A.heat q).value q τ p)) p := by
    have hh := (flow_deriv q (A.bundle p) (τ p)).hasFDerivAt.comp p τ.hasFDerivAt
    exact hh
  rw [← A.at_point q b τ p]
  exact (hr.add hg).congr_of_eventuallyEq
    (.of_forall fun x => (sub_add_cancel _ (g x)).symm)

theorem finite (k : ℕ) : ContDiff ℝ k (A.value q τ) := by
  induction k generalizing A with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact A.value_continuous q τ
  | succ k ih =>
    let e := Module.finBasis ℝ P
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (A.derivative q e τ p).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (A.value q τ) = _ from funext (fun p => (A.derivative q e τ p).fderiv)]
    exact (ContDiff.sum (fun i _ => contDiff_const.smulRight
      (ih (A.variation (e i))))).add (contDiff_const.smulRight (ih (A.heat q)))

theorem smooth_value : ContDiff ℝ ∞ (A.value q τ) :=
  contDiff_infty.mpr (A.finite q τ)

end Family
end BerryTabor.Stationary

