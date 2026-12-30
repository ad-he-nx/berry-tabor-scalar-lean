module

public import BerryTabor.MorseUniform

@[expose] public section


/-! # Smooth dependence of every stationary phase coefficient on the parameter -/
noncomputable section
namespace BerryTabor.Morse
open Set Filter Topology Stationary MeasureTheory
open scoped ContDiff

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E m → ℝ}

open LineDeriv

def flatten (a : P → Amp m) (z : P × E m) := a z.1 z.2

theorem smooth_differentiate {a : P → Amp m} (ha : ContDiff ℝ ∞ (flatten a)) (v : E m) :
    ContDiff ℝ ∞ (flatten fun p => ∂_{v} (a p)) := by
  have he : (flatten fun p => ∂_{v} (a p)) =
      fun z => fderiv ℝ (flatten a) z ((0:P),v) := by
    funext z
    change (∂_{v} (a z.1)) z.2 = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact congrArg (fun L : E m →L[ℝ] ℂ => L v) (partial_deriv ha z.1 z.2)
  rw [he]
  exact (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_lap {a : P → Amp m} (ha : ContDiff ℝ ∞ (flatten a)) (q : Fin m → ℝ) :
    ContDiff ℝ ∞ (flatten fun p => lap q (a p)) := by
  have hu (i : Fin m) :=
    smooth_differentiate (smooth_differentiate ha (axis i)) (axis i)
  unfold flatten
  simp only [lap,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  exact ContDiff.sum fun i _ => contDiff_const.mul (hu i)

theorem smooth_jet {a : P → Amp m} (ha : ContDiff ℝ ∞ (flatten a)) (q : Fin m → ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (fun p => jet q (a p) j) := by
  have he (n : ℕ) : ContDiff ℝ ∞ (flatten fun p => ((lap q)^n) (a p)) := by

    induction n with
    | zero => simpa using ha
    | succ k ih =>
      simp only [pow_succ' (lap q),mul_apply_eq_comp]
      exact smooth_lap ih q
  exact ((he j).comp (contDiff_id.prodMk (contDiff_const (c := (0:E m))))).div_const _

theorem Joint.smooth_coefficient (c : Joint f) {a : P × E m → ℂ}
    (ha : HasCompactSupport a) (hs : tsupport a ⊆ c.domain)
    (hd : ContDiff ℝ ∞ a) (j : ℕ) :
    ContDiff ℝ ∞ (fun p => jet c.q (c.amplitudes ha hs hd p) j) :=
  smooth_jet (a := c.amplitudes ha hs hd) (c.smooth_pull ha hs hd) _ _

end BerryTabor.Morse
