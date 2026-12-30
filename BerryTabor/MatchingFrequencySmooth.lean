module

public import BerryTabor.MatchingFrequencyCharts
public import BerryTabor.IntegralActions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-!
# Smooth compact extensions of the Hamiltonians

Cutting off each scalar Hamiltonian away from the closed box gives
a frequency map which is a genuine gradient at every point of the
ambient Euclidean space and globally Lipschitz.
-/

noncomputable section

namespace BerryTabor.Probe.Jets

open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff
open IntegralActions (Space coord)
open Rare.Box (core)

variable {d : ℕ} {S : Set (Action d)} {f : Action d → ℝ}

theorem cutoff (hc : IsCompact S) (hf : ContDiff ℝ ∞ f) :
    ∃ g : Action d → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x ∈ S, g =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp hc.isBounded
  let R := max r 1
  let b : ContDiffBump (0 : Action d) :=
    ⟨R,R+1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),lt_add_one _⟩
  refine ⟨⇑b * f,b.contDiff.mul hf,b.hasCompactSupport.mul_right,fun x hx => ?_⟩
  have hh : x ∈ Metric.ball 0 b.rIn := Metric.ball_subset_ball (le_max_left _ _) (hr hx)
  filter_upwards [b.eventuallyEq_one_of_mem_ball hh] with y hy
  rw [Pi.mul_apply,hy,Pi.one_apply,one_mul]

theorem frequency_compact (hh : HasCompactSupport f) : HasCompactSupport (frequency f) :=
  (hh.fderiv ℝ).comp_left (g := fun (D : Action d →L[ℝ] ℝ) (i : Fin d) => D (Pi.single i 1)) rfl

theorem frequency_lipschitz (hf : ContDiff ℝ ∞ f) (hh : HasCompactSupport f) :
    ∃ C : ℝ≥0, LipschitzWith C (frequency f) :=
  (smooth_frequency hf).lipschitzWith_of_hasCompactSupport (frequency_compact hh) (by simp)

theorem frequency_eqOn {g : Action d → ℝ} (he : ∀ x ∈ S, g =ᶠ[𝓝 x] f) :
    EqOn (frequency g) (frequency f) S :=
  fun x hx => funext fun i => (part_eq i (he x hx)).eq_of_nhds

theorem directional (x k : Action d) :
    fderiv ℝ f x k = ∑ i, k i * frequency f x i := by
  have he : k = ∑ i, k i • (Pi.single i (1:ℝ) : Action d) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = fderiv ℝ f x (∑ i, k i • (Pi.single i (1:ℝ) : Action d)) :=
      congrArg (fderiv ℝ f x) he
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,frequency,part]

def gradient (f : Action d → ℝ) : Space d → Space d :=
  (coord d).symm ∘ frequency f ∘ coord d

theorem derivative (hf : ContDiff ℝ ∞ f) (x : Space d) :
    HasFDerivAt (f ∘ coord d) (innerSL ℝ (gradient f x)) x := by
  have he : (fderiv ℝ f (coord d x)).comp (coord d).toContinuousLinearMap =
      innerSL ℝ (gradient f x) := by
    ext k
    change fderiv ℝ f (coord d x) (coord d k) = inner ℝ (gradient f x) k
    rw [directional,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial]
    rfl
  rw [← he]
  exact ((hf.differentiable (by simp) _).hasFDerivAt).comp x (coord d).hasFDerivAt

theorem divisor_eq (hf : ContDiff ℝ ∞ f) (x k : Space d) :
    inner ℝ k (gradient f x) = fderiv ℝ (f ∘ coord d) x k := by
  rw [(derivative hf x).fderiv,real_inner_comm]
  rfl

theorem gradient_lipschitz (hf : ContDiff ℝ ∞ f) (hh : HasCompactSupport f) :
    ∃ C : ℝ≥0, LipschitzWith C (gradient f) := by
  obtain ⟨C,hC⟩ := frequency_lipschitz hf hh
  exact ⟨_,(coord d).symm.lipschitzWith.comp (hC.comp (coord d).lipschitzWith)⟩

end BerryTabor.Probe.Jets
