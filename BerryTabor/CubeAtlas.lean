module

public import BerryTabor.RareBox
public import BerryTabor.ConcentrationPrevalence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-! # A compactly supported smooth atlas for the unit action cube -/
noncomputable section
namespace BerryTabor.Cube
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)

def bump (d : ℕ) : ContDiffBump (0 : Point d) := ⟨2,3,by norm_num,by norm_num⟩

def chart (d : ℕ) : Probe.Chart d (Point d) where
  ψ := bump d
  coord i x := bump d x * x i
  ψsmooth := (bump d).contDiff
  ψcompact := (bump d).hasCompactSupport
  coordSmooth i := (bump d).contDiff.mul (contDiff_apply ℝ (fun _ => ℝ) i)
  coordCompact _i := (bump d).hasCompactSupport.mul_right

def atlas (d : ℕ) : Probe.Atlas d (Point d) := fun _ => chart d

variable {d : ℕ}

lemma one {x : Point d} (hx : x ∈ core 0 1) :
    (chart d).ψ =ᶠ[𝓝 x] fun _ => 1 := by
  apply (bump d).eventuallyEq_one_of_mem_ball
  rw [Metric.mem_ball,dist_zero_right]
  suffices ‖x‖ ≤ 1 from this.trans_lt (show 1 < (bump d).rIn from one_lt_two)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 i)]
  simpa [Rare.Box.shift] using hx.2 i

lemma coord {x : Point d} (hx : x ∈ core 0 1) (i : Fin d) : (chart d).coord i x = x i := by
  change (chart d).ψ x * x i = x i
  rw [(one hx).eq_of_nhds, one_mul]

end BerryTabor.Cube

