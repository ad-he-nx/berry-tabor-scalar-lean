module

public import BerryTabor.MatchingFrequencySmooth

@[expose] public section


/-!
# A finite chart system with the true global gradients

The compactly supported Hamiltonians agree with the originals on open
neighborhoods of their respective boxes, including on all faces.
-/

noncomputable section

namespace BerryTabor

open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff

namespace Matching.Charts

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [Fintype J] {μ : Measure E} {D M C : ℝ}

theorem replace_frequency (p : Charts E J μ D M C) {g : J → E → E}
    (hl : ∀ j, ∃ c : ℝ≥0, LipschitzWith c (g j))
    (he : ∀ j, EqOn (p.ω j) (g j) (p.region j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ q : Charts E J μ D M B, q.region = p.region ∧ q.ω = g := by
  choose c hc using hl
  obtain ⟨B,hB⟩ := (finite_range c).bddAbove
  refine ⟨B,B.coe_nonneg,⟨p.region,p.compact,p.jordan,g,?_,?_,?_⟩,rfl,rfl⟩
  · intro j x y
    rw [← dist_eq_norm,← dist_eq_norm]
    exact ((hc j).weaken (hB (mem_range_self j))).dist_le_mul x y
  · intro j x hx
    rw [← he j hx]
    exact p.bound j x hx
  · intro j x y hx hy
    rw [← he j hx,← he j hy]
    exact p.inverse j x y hx hy

end Matching.Charts

namespace Probe.Jets

open IntegralActions (Space coord)
open Rare.Box (core)

variable {d : ℕ} {J : Type} [Fintype J]

theorem smooth_charts (F : J → Batch.Frame d) {L : ℝ} {f : J → Action d → ℝ}
    (hs : ∀ j, ContDiff ℝ ∞ (f j)) (hf : ∀ j, Patch (f j) (core (F j).lo L)) :
    ∃ (H : J → Space d → ℝ) (D M C : ℝ), 0 < D ∧ 0 ≤ M ∧ 0 ≤ C ∧
      ∃ p : Matching.Charts (Space d) J volume D M C,
      (∀ j, p.region j = coord d ⁻¹' core (F j).lo L) ∧
      (∀ j, EqOn (p.ω j) (gradient (f j)) (p.region j)) ∧
      (∀ j, ContDiff ℝ ∞ (H j)) ∧ (∀ j, HasCompactSupport (H j)) ∧
      (∀ j x, x ∈ p.region j → H j =ᶠ[𝓝 x] f j ∘ coord d) ∧
      ∀ j x, HasFDerivAt (H j) (innerSL ℝ (p.ω j x)) x := by
  obtain ⟨D,M,C,hD,hM,_,p,hp,he⟩ := charts (coord d) volume F hf
  choose g hg hc ha using fun j => cutoff (S := core (F j).lo L) isCompact_Icc (hs j)
  have heq (j) : EqOn (gradient (g j)) (gradient (f j)) (p.region j) := by
    rw [hp]
    intro x hx
    exact congrArg (coord d).symm (frequency_eqOn (ha j) hx)
  obtain ⟨B,hB,q,hq,hω⟩ := p.replace_frequency
    (fun j => gradient_lipschitz (hg j) (hc j)) (fun j => (he j).trans (heq j).symm)
  refine ⟨fun j => g j ∘ coord d,D,M,B,hD,hM,hB,q,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [hq,hp]
  · intro j
    rw [hq,hω]
    exact heq j
  · exact fun j => (hg j).comp (coord d).contDiff
  · exact fun j => (hc j).comp_homeomorph (coord d).toHomeomorph
  · intro j x hx
    rw [hq,hp] at hx
    exact (ha j _ hx).comp_tendsto (coord d).continuous.continuousAt
  · intro j x
    rw [hω]
    exact derivative (hg j) x

end Probe.Jets
end BerryTabor
