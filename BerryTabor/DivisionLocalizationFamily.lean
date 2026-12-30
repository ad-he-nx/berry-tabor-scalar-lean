module

public import BerryTabor.DivisionLocalization

@[expose] public section


/-! # Smoothness of the complete symbol in local parameter families -/
noncomputable section
namespace BerryTabor.Canonical.Transport.Plane
open Stationary MeasureTheory Set Topology Filter Function
open Canonical.Division
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {d n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ β : Spatial d} {ρ : Cut (E d)}

namespace Spatial
variable [FiniteDimensional ℝ V]

def LocalGrowth (a : V → Left.Data d → ℂ) : Prop :=
  ∀ v, ∃ g : V × Left.Data d → ℂ, HasTemperateGrowth g ∧
    ∀ᶠ u in 𝓝 v, ∀ z, g (u,z) = a u z

theorem LocalGrowth.of_compact {a : V → Left.Data d → ℂ}
    (ha : ContDiff ℝ ∞ (fun w : V × Left.Data d => a w.1 w.2))
    {K : Set (Left.Data d)} (hk : IsCompact K) (hs : ∀ v, tsupport (a v) ⊆ K) :
    LocalGrowth a := by
  intro v
  obtain ⟨χ,-,he⟩ := cut_exists (isCompact_singleton (x := v)) isOpen_univ (subset_univ _)
  let g := fun w : V × Left.Data d => (χ.val w.1 : ℂ) * a w.1 w.2
  have hg : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (χ.smooth.comp contDiff_fst)).mul ha
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (χ.compact.prod hk)
    intro w hw
    exact ⟨subset_closure (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hw)),
      hs _ (subset_closure (right_ne_zero_of_mul hw))⟩
  refine ⟨g,hc.hasTemperateGrowth hg,?_⟩
  filter_upwards [he v rfl] with u hu z
  simp [g,hu]

theorem localized_smooth (ρ : Cut (E d)) {a : V → Spatial d}
    (ha : ∀ v, HasTemperateGrowth (a v).val)
    (hg : LocalGrowth (fun v => (a v).val)) :
    ContDiff ℝ ∞ (fun w : V × Left.Data d => ((a w.1).localized ρ (ha w.1)).val w.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  obtain ⟨g,hg,he⟩ := hg w.1
  apply (Temp.smooth (𝓕 ρ.schwartz) (Temp.growth_family hg)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually he] with z hz
  simp only [localized,Temp.avg,Temp.raw,hz]

theorem localized_perturbation (ρ : Cut (E d)) {a : V → Spatial d}
    (ha : ∀ v, HasTemperateGrowth (a v).val)
    (hσ : HasTemperateGrowth σ.val) (hg : LocalGrowth (fun v => (a v).val - σ.val)) :
    ContDiff ℝ ∞ (fun w : V × Left.Data d => ((a w.1).localized ρ (ha w.1)).val w.2) := by
  apply localized_smooth ρ ha
  intro v
  obtain ⟨g,hg,he⟩ := hg v
  refine ⟨g + σ.val ∘ Prod.snd,hg.add (hσ.comp (ContinuousLinearMap.snd ℝ V (Left.Data d)).hasTemperateGrowth),?_⟩
  filter_upwards [he] with u hu z
  simp [hu]

end Spatial
end BerryTabor.Canonical.Transport.Plane
