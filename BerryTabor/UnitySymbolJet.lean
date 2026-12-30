module

public import BerryTabor.UnitySymbolClass

@[expose] public section


/-! # Temperate growth of every coefficient of a smooth symbol -/

noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Transport Angular Division Toroidal.FourierLocal Function
open Rare.Box (Point)
open scoped ContDiff
variable {d n k N : ℕ}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {r δ : ℝ} {a : ℝ → PhasePoint d → ℂ}

namespace JointBounds

variable (ha : JointBounds a δ r)


def step (a : ℝ → PhasePoint d → ℂ) (h : ℝ) (w : PhasePoint d) : ℂ :=
  fderiv ℝ (uncurry a) (h,w) (1,0)

def parameter (a : ℝ → PhasePoint d → ℂ) (n : ℕ) (h : ℝ) (w : PhasePoint d) :=
  iteratedDeriv n (fun t => a t w) h

include ha

theorem step_eq (w : PhasePoint d) : (fun t => step a t w) = deriv (fun t => a t w) := by
  funext t
  have hh : HasFDerivAt (fun s : ℝ => (s,w)) (ContinuousLinearMap.inl ℝ ℝ (PhasePoint d)) t :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have he := ((ha.smooth.differentiable (by simp) _).hasFDerivAt.comp t hh).hasDerivAt.deriv
  exact he.symm

theorem stepped : JointBounds (step a) δ r := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ (uncurry a)) := ha.smooth.fderiv_right (by simp)
  refine ⟨hs.clm_apply contDiff_const,fun n => ?_⟩
  obtain ⟨C,hC,hc⟩ := ha.estimate (n+1)
  let v : Left.Data d := (1,0)
  refine ⟨‖v‖*C,by positivity,fun h hh w => ?_⟩
  have hu := norm_iteratedFDeriv_clm_apply_const (c := v) (x := (h,w))
    hs.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)
  rw [norm_iteratedFDeriv_fderiv] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (hc _ hh w) (norm_nonneg _))

theorem parameters (n : ℕ) : JointBounds (parameter a n) δ r := by
  induction n generalizing a with
  | zero =>
    rw [show parameter a 0 = a from funext fun _ => funext fun _ => by simp [parameter]]
    exact ha
  | succ n ih =>
    have he : parameter a (n+1) = parameter (step a) n := by
      funext h w
      rw [parameter,parameter,iteratedDeriv_succ',ha.step_eq w]
    rw [he]
    exact ih ha.stepped

theorem parameter_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 δ, ∀ w : PhasePoint d,
      ‖iteratedDeriv n (fun t => a t w) h‖ ≤ C * symbolWeight r (coord d w.2) := by
  obtain ⟨C,hC,hc⟩ := (ha.parameters n).estimate 0
  refine ⟨C,hC,fun h hh w => ?_⟩
  have he := hc _ hh w
  rw [norm_iteratedFDeriv_zero] at he
  exact he

end JointBounds
end BerryTabor.Canonical.Unity
