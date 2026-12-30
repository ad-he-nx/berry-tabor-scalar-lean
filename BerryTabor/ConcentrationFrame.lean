module

public import BerryTabor.ConcentrationUnitBorel
public import BerryTabor.MatchingFrame

@[expose] public section


/-!
# Affine coordinate changes on the space of smooth Hamiltonians

The signed scale may be zero. In both directions each derivative on
the target pulls back to the corresponding derivative on the origin
space multiplied by a fixed scalar.
-/

noncomputable section

namespace BerryTabor.Batch.Frame

open Probe Filter MeasureTheory Set Topology
open Rare.Box (Point)
open scoped ContDiff

variable {d : ℕ} (F : Frame d)

def pull (L : ℝ) (H : Variation (Point d)) : Variation (Point d) :=
  ⟨H.val ∘ F.chart L, H.smooth.comp (F.chart_smooth L)⟩

def push (L : ℝ) (H : Variation (Point d)) : Variation (Point d) :=
  ⟨H.val ∘ F.locate L, H.smooth.comp (F.locate_smooth L)⟩

private theorem affine_continuous (f : Variation (Point d) → Variation (Point d))
    (b : Point d) (a : ℝ)
    (hf : ∀ H, (f H).val = fun x => H.val (b + a • x)) :
    Continuous f := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Variation (Point d) × Point d =>
    iteratedFDeriv ℝ k (f z.1).val z.2)
  have he (H : Variation (Point d)) (x : Point d) :
      iteratedFDeriv ℝ k (f H).val x = a^k • iteratedFDeriv ℝ k H.val (b + a • x) := by
    have hh : ContDiff ℝ k (fun y => H.val (b + y)) :=
      (H.smooth.of_le (by simp)).comp (contDiff_const.add contDiff_id)
    rw [hf,iteratedFDeriv_comp_const_smul a hh]
    simp only [iteratedFDeriv_comp_add_left]
  simp_rw [he]
  have hc : Continuous (fun z : Variation (Point d) × Point d => b + a • z.2) := by fun_prop
  exact ((Cube.variation_joint d k).comp (continuous_fst.prodMk hc)).const_smul (a^k)

theorem pull_continuous (L : ℝ) : Continuous (F.pull L) := by
  apply affine_continuous _ (F.chart L 0) (if F.rev then -L else L)
  intro H
  funext x
  apply congrArg H.val
  ext i
  simp only [chart,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  split <;> ring

theorem push_continuous (L : ℝ) : Continuous (F.push L) := by
  apply affine_continuous _ (F.locate L 0) (if F.rev then -L⁻¹ else L⁻¹)
  intro H
  funext x
  apply congrArg H.val
  ext i
  simp only [locate,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,div_eq_mul_inv]
  split <;> ring

end BerryTabor.Batch.Frame

