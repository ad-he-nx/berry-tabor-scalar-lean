module

public import BerryTabor.CubeAtlas

@[expose] public section


/-! # Joint continuity of the first two derivatives of the perturbed action -/
noncomputable section
namespace BerryTabor.Cube
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point core)

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z]

def Joint (f : Z → E → F) := ∀ n : ℕ,
    Continuous fun z : Z × E => iteratedFDeriv ℝ n (f z.1) z.2

theorem Joint.derivative {f : Z → E → F} (h : Joint f) :
    Joint fun z => fderiv ℝ (f z) := by
  intro n
  have hc := (continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.comp (h (n+1))
  simpa only [Function.comp_def,iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using hc

theorem Joint.continuous {f : Z → E → F} (h : Joint f) :
    Continuous (Function.uncurry f) := by
  change Continuous fun z : Z × E => f z.1 z.2
  simpa only [Function.comp_def,continuousMultilinearCurryFin0_apply,
    iteratedFDeriv_zero_apply] using (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (h 0)

variable {d : ℕ} (H : Point d → ℝ) (N : ℕ)

def proposed (ξ : Draw d) (x : Point d) := H x + ((atlas d).probe N ξ).val x

lemma smooth (hH : ContDiff ℝ ∞ H) (ξ : Draw d) : ContDiff ℝ ∞ (proposed H N ξ) :=
  hH.add ((atlas d).probe N ξ).smooth

lemma joint (hH : ContDiff ℝ ∞ H) : Joint (proposed H N) := by
  intro k
  have hv : Continuous fun z : Draw d × Point d =>
      iteratedFDeriv ℝ k ((atlas d).probe N z.1).val z.2 := by
    have hc : Continuous (Variation.jets (E := Point d)) := continuous_induced_dom
    exact (((continuous_apply k).comp (hc.comp ((atlas d).probe_continuous N))).comp
      continuous_fst).eval continuous_snd
  have he (ξ : Draw d) (x : Point d) :
      iteratedFDeriv ℝ k (proposed H N ξ) x = iteratedFDeriv ℝ k H x +
        iteratedFDeriv ℝ k ((atlas d).probe N ξ).val x := by
    exact iteratedFDeriv_add_apply (hH.contDiffAt.of_le (by simp))
      (((atlas d).probe N ξ).smooth.contDiffAt.of_le (by simp))
  simp_rw [he]
  exact ((hH.continuous_iteratedFDeriv (by simp)).comp continuous_snd).add hv

end BerryTabor.Cube

