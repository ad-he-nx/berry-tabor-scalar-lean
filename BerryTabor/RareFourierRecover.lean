module

public import BerryTabor.RarePolarScalar

@[expose] public section


/-!
# Real angular symbols from Hermitian summable coefficients

Absolute summability gives uniform convergence in the continuous
functions on the torus. Orthogonality recovers each coefficient,
and conjugating and reversing the sum gives reality.
-/

open Filter Topology MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace BerryTabor.Polar
open UnitAddTorus
open Rare.Box (Label)
open Toroidal.Angular (Angle)

local instance polarRecoverSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance polarRecoverProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem recover {m : ℕ} (a : Label m → ℂ) (hs : Summable (fun w => ‖a w‖))
    (hr : ∀ w, a (-w) = conj (a w)) :
    ∃ f : Angle m → ℝ, Continuous f ∧ ∀ w, a w = mFourierCoeff (fun t => (f t : ℂ)) w := by
  let g : C(Angle m,ℂ) := ∑' w : Label m, a w • mFourier w
  have hg : HasSum (fun w : Label m => a w • mFourier w) g := by
    refine Summable.hasSum (Summable.of_norm ?_)
    simpa only [norm_smul,mFourier_norm,mul_one] using hs
  have hreal (t : Angle m) : conj (g t) = g t := by
    have hu : HasSum (fun w => a w * mFourier w t) (g t) := by
      simpa only [map_smul,smul_eq_mul] using! (ContinuousMap.evalCLM ℂ t).hasSum hg
    rw [← hu.tsum_eq, Complex.conj_tsum]
    exact (tsum_congr (fun w => by rw [map_mul,← hr,← mFourier_neg]; rfl)).trans
      ((Equiv.neg (Label m)).tsum_eq (fun w => a w * mFourier w t))
  have he : (fun t => ((g t).re : ℂ)) = g := by
    funext t
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im (hreal t)
      simp only [Complex.conj_im] at h
      rw [Complex.ofReal_im]
      linarith
  refine ⟨fun t => (g t).re,Complex.continuous_re.comp g.continuous,fun w => ?_⟩
  have hl : HasSum (fun i => a i • mFourierLp 2 i) (g.toLp 2 volume ℂ) := by
    simpa only [map_smul] using! (ContinuousMap.toLp 2 volume ℂ).hasSum hg
  have hu : HasSum (fun i => inner ℂ (mFourierLp 2 w) (a i • mFourierLp 2 i))
      (inner ℂ (mFourierLp 2 w) (g.toLp 2 volume ℂ)) :=
    (innerSL ℂ (mFourierLp 2 w)).hasSum hl
  rw [he,← mFourierCoeff_toLp,← mFourierBasis_repr,HilbertBasis.repr_apply_apply,
    coe_mFourierBasis,← hu.tsum_eq,tsum_eq_single w]
  · rw [inner_smul_right,orthonormal_iff_ite.mp orthonormal_mFourier]
    simp
  · intro j hj
    rw [inner_smul_right,orthonormal_iff_ite.mp orthonormal_mFourier]
    simp [Ne.symm hj]

end BerryTabor.Polar
