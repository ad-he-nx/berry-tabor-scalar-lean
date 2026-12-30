module

public import BerryTabor.DivisionMoment

@[expose] public section


/-! # A continuous Schwartz seminorm dominating the rescaled Fourier moments -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

namespace Tail

def weight (d k : ℕ) (t : E d) := (2 + ‖t‖^2)^k

theorem growth (d k : ℕ) : HasTemperateGrowth (weight d k) :=
  ((HasTemperateGrowth.const 2).add (hasTemperateGrowth_norm_sq (H := E d))).pow k

def lift (k : ℕ) (u : Amp d) : Amp d := SchwartzMap.smulLeftCLM ℂ (weight d k) (𝓕 u)

def cap (k : ℕ) (u : Amp d) := ∫ t, ‖lift k u t‖

theorem cap_continuous (k : ℕ) : Continuous (cap (d := d) k) := by
  have hf : Continuous (fun u : Amp d => 𝓕 u) := FourierTransform.continuous_fourier
  have hu : Continuous (lift (d := d) k) :=
    (SchwartzMap.smulLeftCLM ℂ (weight d k)).continuous.comp hf
  simpa only [SchwartzMap.norm_toLp_one,Function.comp_def,cap] using!
    (SchwartzMap.continuous_toLp (p := 1) (μ := volume (α := E d))).norm.comp hu

@[simp] theorem cap_zero (k : ℕ) : cap (d := d) k 0 = 0 := by
  simp [cap,lift]

variable {h : ℝ} (k : ℕ) (u : Amp d)

theorem weight_le (hh : ‖h‖ ≤ 1) (t : E d) :
    ‖(𝓕 u) t‖ * (1 + ‖h • t‖)^k ≤ ‖lift k u t‖ := by
  rw [lift,SchwartzMap.smulLeftCLM_apply_apply (growth d k),norm_smul (weight d k t),weight,
    Real.norm_of_nonneg (by positivity),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have he : ‖h • t‖ ≤ ‖t‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hh
  nlinarith [sq_nonneg (‖t‖-1)]

theorem moment_integrable (hh : ‖h‖ ≤ 1) :
    Integrable (fun t => ‖(𝓕 u) t‖ * (1 + ‖h • t‖)^k) := by
  have hc : Continuous (fun t => ‖(𝓕 u) t‖ * (1 + ‖h • t‖)^k) :=
    (𝓕 u).continuous.norm.mul ((continuous_const.add
      ((continuous_const (y := h)).smul continuous_id).norm).pow _)
  refine (lift k u).integrable.norm.mono' hc.aestronglyMeasurable
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact weight_le k u hh t

theorem moment_le (hh : ‖h‖ ≤ 1) : moment k h u ≤ cap k u :=
  integral_mono (moment_integrable k u hh) (lift k u).integrable.norm (weight_le k u hh)

end Tail
end BerryTabor.Canonical.Transport.Plane
