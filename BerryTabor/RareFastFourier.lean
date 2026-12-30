module

public import BerryTabor.RarePhaseSum
public import BerryTabor.RarePolarScalar
public import BerryTabor.RarePhaseLeading

@[expose] public section


/-!
# Smooth angular reconstruction

The derivatives of a character grow polynomially in its frequency.
Rapid weighted derivative bounds therefore yield joint smoothness
in the action and the angle.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BerryTabor.Polar
open UnitAddTorus IntegralActions Toroidal
open Rare.Box (Label Point)
open Angular (Angle project)

local instance polarFastFourierSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance polarFastFourierProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {m : ℕ}

private def rate (k : lattice m) : Space m × Space m →L[ℝ] ℝ :=
  (innerSL ℝ (k : Space m)).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem rate_le (k : lattice m) : ‖rate k‖ ≤ 1 + ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  exact (norm_inner_le_norm (k : Space m) x.2).trans
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (norm_snd_le x) (norm_nonneg _)
      (by positivity))

private theorem fast_lift {f : lattice m → Space m → ℂ} (hf : PhaseShift.Fast f) :
    ContDiff ℝ ∞ (fun x : Space m × Space m =>
      ∑' k, PhaseShift.cycle (rate k x) * f k x.1) := by
  have hh := hf.comp (ContinuousLinearMap.fst ℝ (Space m) (Space m))
  apply PhaseShift.Fast.tsum
  refine hh.mul (g := fun k => PhaseShift.cycle ∘ rate k)
    (fun k => PhaseShift.cycle_smooth.comp (rate k).contDiff) ?_
  intro n
  obtain ⟨C,hC,hc⟩ := PhaseShift.cycle_bound n
  refine ⟨C,hC,fun k x => ?_⟩
  exact (PhaseShift.compose_bound (rate k) PhaseShift.cycle_smooth n x).trans
    (mul_le_mul (hc n le_rfl _) (pow_le_pow_left₀ (norm_nonneg _) (rate_le k) n)
      (by positivity) hC)

theorem regular_of_fast {a : Space m → Angle m → ℝ} (hc : ∀ x, Continuous (a x))
    (hK : ∃ K : Set (Space m), IsCompact K ∧ ∀ x ∉ K, ∀ t, a x t = 0)
    (hf : PhaseShift.Fast (fun k : lattice m => fun x =>
      mFourierCoeff (fun v => (a x v : ℂ)) ((integerAction m).symm k))) : Angular.Regular a := by
  let f (k : lattice m) (x : Space m) :=
    mFourierCoeff (fun v => (a x v : ℂ)) ((integerAction m).symm k)
  let L (x : Space m × Point m) := (x.1,(2 * Real.pi) • (coord m).symm x.2)
  have hl : ContDiff ℝ ∞ L := contDiff_fst.prodMk
    (((coord m).symm.contDiff.comp contDiff_snd).const_smul _)
  have he (x : Space m × Point m) :
      (∑' k, PhaseShift.cycle (rate k (L x)) * f k (L x).1) = (a x.1 (project x.2) : ℂ) := by
    let u : C(Angle m,ℂ) := ⟨fun v => (a x.1 v : ℂ),Complex.continuous_ofReal.comp (hc x.1)⟩
    have hg (z : Label m) : f (integerAction m z) (L x).1 = mFourierCoeff u z := by
      simp only [f,Equiv.symm_apply_apply]
      rfl
    have hs : Summable (mFourierCoeff u) := by
      have hh := (integerAction m).summable_iff.mpr (hf.summable (L x).1)
      change Summable (fun z => f (integerAction m z) (L x).1) at hh
      simpa only [hg] using hh
    have ht (k : lattice m) : PhaseShift.cycle (rate k (L x)) =
        mFourier (Angular.label k) (project x.2) := by
      change PhaseShift.cycle ⟪(k : Space m),(L x).2⟫ = _
      rw [real_inner_comm,PhaseShift.character,PhaseShift.angle]
      dsimp only [L]
      rw [inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0),
        ContinuousLinearEquiv.apply_symm_apply]
    rw [← (integerAction m).tsum_eq]
    simp_rw [ht,Angular.label_integerAction,hg,mul_comm (mFourier _ _)]
    exact (hasSum_mFourier_series_apply_of_summable hs (project x.2)).tsum_eq
  refine ⟨?_,hK⟩
  have hd : ContDiff ℝ ∞ (fun x : Space m × Point m =>
      (a x.1 (project x.2) : ℂ)) := by
    rw [← funext he]
    exact (fast_lift hf).comp hl
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    (Complex.reCLM.contDiff.comp hd)

end BerryTabor.Polar
