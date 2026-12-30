module

public import BerryTabor.BilinearSymbol
public import BerryTabor.DivisionJet

@[expose] public section


/-! # With a moving stationary parameter, two transverse derivatives pay for one jet -/
noncomputable section
namespace BerryTabor.Stationary
open MeasureTheory Set Topology Filter Canonical.Division Morse
open scoped ContDiff
open LineDeriv
variable {d n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem flat_direction {a : P → Amp d} {x : P × E d} (ha : ContDiff ℝ ∞ (flatten a))
    (hf : Flat (n+1) (flatten a) x) (v : E d) :
    Flat n (flatten fun p => ∂_{v} (a p)) x := by
  have he : (flatten fun p => ∂_{v} (a p)) =
      fun z => fderiv ℝ (flatten a) z ((0:P),v) := by
    funext z
    change (∂_{v} (a z.1)) z.2 = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact congrArg (fun L : E d →L[ℝ] ℂ => L v) (partial_deriv ha z.1 z.2)
  rw [he]
  exact (hf.deriv (Nat.lt_succ_self _)).post (ha.fderiv_right (by simp))
    (ContinuousLinearMap.apply ℝ ℂ (0,v))

theorem flat_lap {a : P → Amp d} {x : P × E d} (ha : ContDiff ℝ ∞ (flatten a))
    (hf : Flat (n+2) (flatten a) x) (q : Fin d → ℝ) :
    Flat n (flatten fun p => lap q (a p)) x := by
  let c (i : Fin d) := Complex.I / (4 * (Real.pi : ℂ) * q i)
  let u (i : Fin d) := flatten (fun p => ∂_{axis i} (∂_{axis i} (a p)))
  have hu (i : Fin d) : ContDiff ℝ ∞ (u i) :=
    smooth_differentiate (smooth_differentiate ha (axis i)) (axis i)
  have he : (flatten fun p => lap q (a p)) = ∑ i, (fun z => c i * u i z) := by
    funext z
    simp only [flatten,lap,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
      Finset.sum_apply]
    rfl
  rw [he]
  refine Flat.sum _ (fun i => contDiff_const.mul (hu i)) (fun i => ?_)
  have hv := flat_direction (smooth_differentiate ha (axis i)) (flat_direction ha hf (axis i)) (axis i)
  exact hv.post (hu i) (ContinuousLinearMap.mul ℝ ℂ (c i))

namespace Family
variable [FiniteDimensional ℝ P] (A : Family P d)

theorem flat_value (q : Fin d → ℝ) (τ : P →L[ℝ] ℝ) {p : P} (hp : τ p = 0)
    (hf : Flat (2*n) A.a (p,0)) : Flat n (A.value q τ) p := by
  induction n generalizing A with
  | zero => intro i hi; omega
  | succ n ih =>
    apply Flat.of_deriv
    · rw [value,hp,flow_zero]
      exact hf.at_zero (by omega)
    let e := Module.finBasis ℝ P
    rw [show fderiv ℝ (A.value q τ) = _ from funext (fun z => (A.derivative q e τ z).fderiv)]
    let u i := fun z => (coordinate e i).smulRight ((A.variation (e i)).value q τ z)
    have hu : (fun z => ∑ i, (coordinate e i).smulRight ((A.variation (e i)).value q τ z)) = ∑ i, u i :=
      funext (fun z => (Finset.sum_apply z _ u).symm)
    suffices hj : Flat n ((∑ i, u i) + (fun z => τ.smulRight ((A.heat q).value q τ z))) p by
      rw [← hu] at hj
      exact hj
    refine Flat.add ?_ ?_ ?_ ?_
    · refine Flat.sum _ (fun i => contDiff_const.smulRight ((A.variation (e i)).smooth_value q τ))
        (fun i => ?_)
      have hv : Flat (2*n) (A.variation (e i)).a (p,0) :=
        (hf.deriv (by omega : 2*n < 2*(n+1))).post (A.smooth.fderiv_right (by simp))
          (ContinuousLinearMap.apply ℝ ℂ (e i,0))
      exact (ih _ hv).post ((A.variation (e i)).smooth_value q τ)
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ P ℂ (coordinate e i))
    · have hv : Flat (2*n) (A.heat q).a (p,0) :=
        flat_lap (a := A.bundle) A.smooth (hf.mono (by omega)) q
      exact (ih _ hv).post ((A.heat q).smooth_value q τ)
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ P ℂ τ)
    · rw [← hu]
      exact ContDiff.sum (fun i _ => contDiff_const.smulRight ((A.variation (e i)).smooth_value q τ))
    · exact contDiff_const.smulRight ((A.heat q).smooth_value q τ)

end Family
end BerryTabor.Stationary
