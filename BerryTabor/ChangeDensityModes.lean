module

public import BerryTabor.ChangeDensityNormalized
public import BerryTabor.TransverseSeries

@[expose] public section


/-!
# Rapid expansion with prescribed principal Fourier modes

The full remainder is summable in the lattice difference, uniformly
in both the base label and the offset. The leading mode is the ordinary
Fourier transform of the prescribed function in the angle variable.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open MeasureTheory Set Filter Topology Stationary Toroidal IntegralActions
open Rare.Box (Label)
open scoped FourierTransform ContDiff
variable {d : ℕ}

namespace AngularOutput

theorem leading_of_trace (R : AngularOutput d) {g : E d × E d → ℂ}
    (h : ∀ x, R.b (diagPoint x) = g x) (x : E d) (w : Label d) :
    R.coefficients 0 () x (integerAction d w) =
      𝓕 (fun y => g (y,x)) (integerAction d w) := by
  rw [R.leading,SchwartzMap.fourier_coe]
  have he : ⇑(Morse.bundled R.compact R.smooth (0,x,x)) = fun y => g (y,x) :=
    funext fun y => h (y,x)
  rw [he]

theorem summable_error (R : AngularOutput d) (k : ℕ) :
    ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
      ∀ θ : Offset d, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z w : Label d,
        ‖R.evaluate h (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z) -
          Polar.complexEntry k θ R.coefficients h z w‖ ≤ B w * h^k := by
  obtain ⟨B,hB,hb,he⟩ := R.series.error k
  refine ⟨B,hB,hb,fun θ h hp hl z w => ?_⟩
  have hu : Polar.complexEntry k θ R.coefficients h z w =
      ∑ i ∈ Finset.range k, (h:ℂ)^i * R.series.coeff i (Stationary.midpoint θ h z w) w := by
    unfold Polar.complexEntry
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coefficients,Equiv.symm_apply_apply,Stationary.midpoint]
  rw [hu,R.value θ hp]
  exact he h hp hl _ w

end AngularOutput

theorem Overlap.realize_modes (U : Overlap d) :
    ∃ V ∈ 𝓝 U.a, ∃ χ : Data d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U.safeSet ∧ χ =ᶠ[𝓝 U.base] 1 ∧
      ∀ g : E d × E d → ℂ, ContDiff ℝ ∞ g → tsupport g ⊆ V →
      ∃ T : Term d, T.U = U ∧ T.A = U.amplitude χ g ∧ HasCompactSupport T.A ∧
        (∀ x w, T.result.coefficients 0 () x (integerAction d w) =
          𝓕 (fun y => g (y,x)) (integerAction d w)) ∧
        (∀ k, RapidModes (T.result.coefficients k) ∧
          RapidModes.Uniform (T.result.coefficients k)) ∧
        ∀ k : ℕ, ∃ B : Label d → ℝ, Summable B ∧ (∀ w, 0 ≤ B w) ∧
          ∀ θ : Offset d, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z w : Label d,
            ‖U.contribution (U.amplitude χ g) h
                (Polar.actionPoint θ h (z+w)) (Polar.actionPoint θ h z) -
              Polar.complexEntry k θ T.result.coefficients h z w‖ ≤ B w * h^k := by
  obtain ⟨V,hV,χ,hχ,hc,hi,he,hr⟩ := U.realize_principal
  refine ⟨V,hV,χ,hχ,hc,hi,he,fun g hg hs => ?_⟩
  obtain ⟨T,hu,ha,hk,ht,hval⟩ := hr g hg hs
  refine ⟨T,hu,ha,hk,T.result.leading_of_trace ht,
    fun k => ⟨T.result.rapid k,T.result.uniform k⟩,fun k => ?_⟩
  obtain ⟨B,hB,hb,herr⟩ := T.result.summable_error k
  refine ⟨B,hB,hb,fun θ h hp hl z w => ?_⟩
  rw [hval h hp]
  exact herr θ h hp hl z w

end BerryTabor.Canonical.Transport
