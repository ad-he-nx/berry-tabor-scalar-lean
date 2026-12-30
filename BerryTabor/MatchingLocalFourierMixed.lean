module

public import BerryTabor.MatchingLocalFourierMatrix

@[expose] public section


/-! # The matrix commutator hypothesis follows from mixed symbol estimates -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Classical

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instMixedCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instMixedProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} (A : Classical d)

abbrev Pair (d : ℕ) := ℂ × (Point d [×(decayOrder d)]→L[ℝ] ℂ)

def mixed (t : Angle d) (y ξ : Point d) : Pair d :=
  (asAngular A.val ξ t,iteratedFDeriv ℝ (decayOrder d) (asAngular A.val ξ ∘ project) y)

def MixedBounds :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ t y, Differentiable ℝ (A.mixed t y) ∧
    ∀ ξ, ‖fderiv ℝ (A.mixed t y) ξ‖ ≤ D * A.weight ξ

theorem difference (h : A.MixedBounds) : A.principal.Difference := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨N,C,hC,hc⟩ := A.temperate.vector_shift (G := Pair d) hD
  refine ⟨N,envelope C,envelope_summable C,envelope_nonneg hC,?_⟩
  intro h hh hh' k l n
  let ξ := latticePoint h n
  let η := latticePoint h (n+l)
  let W := h * freq l ^ N * A.weight ξ
  have hp : 0 < W := mul_pos (mul_pos hh (pow_pos (zero_lt_one.trans_le (freq_ge l)) _))
    (A.temperate.pos ξ)
  let f := asAngular A.val
  let g := f η - f ξ
  have hu (t y) : ‖A.mixed t y η - A.mixed t y ξ‖ ≤ C * W :=
    (hc (A.mixed t y) (he t y).1 (he t y).2 h hh hh' l n).trans_eq (by unfold W ξ; ring!)
  have hs : ∀ x, ContDiff ℝ ∞ (f x ∘ project) := A.angular.choose_spec.2.smooth
  have hb : AngularBounds (fun _ : Point d => W) C (fun _ => g) := by
    refine ⟨fun _ => (hs η).sub (hs ξ),fun _ t => ?_,fun _ y => ?_⟩
    · exact (norm_fst_le _).trans (hu t 0)
    change ‖iteratedFDeriv ℝ (decayOrder d) ((f η ∘ project) - (f ξ ∘ project)) y‖ ≤ _
    rw [iteratedFDeriv_sub ((hs η).of_le (by simp)) ((hs ξ).of_le (by simp)),Pi.sub_apply]
    exact (norm_snd_le _).trans (hu 0 y)
  have hsub : A.principal.mode k η - A.principal.mode k ξ =
      mFourierCoeff g k := by
    have hu : Continuous (f η) := A.angular.choose_spec.2.continuous η
    have hv : Continuous (f ξ) := A.angular.choose_spec.2.continuous ξ
    change mFourierCoeff (f η) k - mFourierCoeff (f ξ) k = mFourierCoeff (f η-f ξ) k
    unfold mFourierCoeff
    simp only [Pi.sub_apply,smul_eq_mul,mul_sub]
    rw [integral_sub]
    · exact ((mFourier (-k)).continuous.mul hu).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((mFourier (-k)).continuous.mul hv).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hsub]
  exact (hb.estimate hC (fun _ => hp) k 0).trans_eq (by unfold W ξ; ring!)

end BerryTabor.Toroidal.FourierLocal.Classical
