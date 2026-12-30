module

public import BerryTabor.ConcentrationUnitBorel
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section


/-! # Continuous localization in the compact-open smooth topology -/
noncomputable section
namespace BerryTabor.Cube
open Probe Filter MeasureTheory Set Topology
open scoped ContDiff
open Rare.Box (Point)

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z]

/-- At each derivative order the binomial bound controls the change in
the product by a finite sum of changes in lower derivatives. -/
theorem Joint.mul_left {f : Z → E → ℝ} (hf : Joint f) (sf : ∀ z, ContDiff ℝ ∞ (f z))
    {g : E → ℝ} (sg : ContDiff ℝ ∞ g) :
    Joint fun z x => g x * f z x := by
  intro k
  apply continuous_iff_continuousAt.mpr
  intro z
  let B (y : Z × E) (i : ℕ) :=
    (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y.2‖ *
      ‖iteratedFDeriv ℝ (k-i) (f y.1) y.2 - iteratedFDeriv ℝ (k-i) (f z.1) y.2‖
  have hc : Continuous fun y => ∑ i ∈ Finset.range (k+1), B y i := by
    refine continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((sg.continuous_iteratedFDeriv
        (by simp : (i : WithTop ℕ∞) ≤ ∞)).comp continuous_snd).norm).mul ?_
    exact ((hf _).sub (((sf _).continuous_iteratedFDeriv (by simp)).comp continuous_snd)).norm
  have hb : Tendsto (fun y => ∑ i ∈ Finset.range (k+1), B y i) (𝓝 z) (𝓝 0) := by
    simpa [B] using hc.tendsto z

  have ht : Tendsto (fun y : Z × E => iteratedFDeriv ℝ k (fun x => g x * f y.1 x) y.2 -
      iteratedFDeriv ℝ k (fun x => g x * f z.1 x) y.2) (𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm (fun y => ?_) hb
    have le := norm_iteratedFDeriv_mul_le sg ((sf y.1).sub (sf z.1)) y.2
      (n := k) (by simp)
    have he : (fun x => g x * (f y.1 x - f z.1 x)) =
        (fun x => g x * f y.1 x) - (fun x => g x * f z.1 x) := by
      ext x
      simp only [Pi.sub_apply,mul_sub]
    rw [he,iteratedFDeriv_sub_apply ((sg.mul (sf y.1)).contDiffAt.of_le (by simp))
      ((sg.mul (sf z.1)).contDiffAt.of_le (by simp))] at le
    refine le.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    unfold B
    rw [show (fun x => f y.1 x - f z.1 x) = f y.1 - f z.1 from rfl,
      iteratedFDeriv_sub_apply ((sf y.1).contDiffAt.of_le (by simp))
      ((sf z.1).contDiffAt.of_le (by simp))]
  have hh : Continuous fun y : Z × E =>
      iteratedFDeriv ℝ k (fun x => g x * f z.1 x) y.2 :=
    ((sg.mul (sf z.1)).continuous_iteratedFDeriv (by simp)).comp continuous_snd
  unfold ContinuousAt
  simpa only [sub_add_cancel,zero_add] using ht.add (hh.tendsto z)

variable {d : ℕ}

def mul (g f : Variation (Point d)) : Variation (Point d) :=
  ⟨fun x => g.val x * f.val x,g.smooth.mul f.smooth⟩

lemma mul_continuous (g : Variation (Point d)) : Continuous (mul g) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((variation_joint d).mul_left (fun f => f.smooth) g.smooth) k

end BerryTabor.Cube

