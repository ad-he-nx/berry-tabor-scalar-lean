module

public import BerryTabor.MatchingLocalFourierSymbol

@[expose] public section


/-!
# Uniform Fourier bounds from smooth angular symbols

A finite number of ordinary angular derivative bounds supplies the
summable majorants used by the local principal equation. The same
estimate handles an h-dependent complex lower-order amplitude.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open IntegralActions (lattice)
open scoped ContDiff Classical

variable {d : ℕ} {p : Point d → ℝ} {C : ℝ} {f : Point d → Angle d → ℂ}

def decayOrder (d : ℕ) := Module.finrank ℤ (lattice d) + 1

structure AngularBounds (p : Point d → ℝ) (C : ℝ) (f : Point d → Angle d → ℂ) : Prop where
  smooth : ∀ ξ, ContDiff ℝ ∞ (f ξ ∘ project)
  bound : ∀ ξ t, ‖f ξ t‖ ≤ C * p ξ
  derivative : ∀ ξ y, ‖iteratedFDeriv ℝ (decayOrder d) (f ξ ∘ project) y‖ ≤ C * p ξ

def envelope (C : ℝ) (k : Label d) :=
  max C (C * factor d ^ decayOrder d) * 2^decayOrder d * (freq k ^ decayOrder d)⁻¹

theorem envelope_summable (C : ℝ) :
    Summable (envelope (d := d) C) := by
  apply (Angular.frequencies d).summable_iff.mp
  simp only [Function.comp_def,envelope,freq,Equiv.symm_apply_apply]
  exact (RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _)).mul_left _

theorem envelope_nonneg (hC : 0 ≤ C) (k : Label d) : 0 ≤ envelope C k := by
  have hf : 0 ≤ freq k := zero_le_one.trans (freq_ge k)
  unfold envelope
  positivity

namespace AngularBounds

def mode (f : Point d → Angle d → ℂ) (k : Label d) (ξ : Point d) :=
  mFourierCoeff (f ξ) k

theorem continuous (hf : AngularBounds p C f) (ξ : Point d) : Continuous (f ξ) :=
  ((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
    (hf.smooth ξ).continuous

theorem estimate (hf : AngularBounds p C f) (hC : 0 ≤ C)
    (hp : ∀ ξ, 0 < p ξ) (k : Label d) (ξ : Point d) :
    ‖mode f k ξ‖ ≤ envelope C k * p ξ := by
  obtain ⟨l,rfl⟩ := (Angular.frequencies d).surjective k
  let N := decayOrder d
  have he := avg_decay (hf.continuous ξ) (hf.smooth ξ) (mul_nonneg hC (hp ξ).le)
    (hf.derivative ξ) (fun y => hf.bound ξ (project y)) l
  have hh : mode f (Angular.frequencies d l) ξ = avg (f ξ) l := rfl
  rw [hh,envelope,freq,Equiv.symm_apply_apply,mul_right_comm,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine he.trans_eq ?_
  rw [mul_right_comm C (p ξ),← max_mul_of_nonneg _ _ (hp ξ).le,mul_right_comm]

theorem synthesis (hf : AngularBounds p C f) (hC : 0 ≤ C)
    (hp : ∀ ξ, 0 < p ξ) (t : Angle d) (ξ : Point d) :
    HasSum (fun k => mFourier k t * mode f k ξ) (f ξ t) := by
  let g : C(Angle d,ℂ) := ⟨f ξ,hf.continuous ξ⟩
  have hs : Summable (mFourierCoeff g) :=
    Summable.of_norm_bounded ((envelope_summable C).mul_right (p ξ))
      (fun k => hf.estimate hC hp k ξ)
  simpa only [smul_eq_mul,mul_comm (mFourierCoeff g _) ] using! hasSum_mFourier_series_apply_of_summable hs t

end AngularBounds
end BerryTabor.Toroidal.FourierLocal
