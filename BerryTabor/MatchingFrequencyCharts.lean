module

public import BerryTabor.MatchingFrequency
public import BerryTabor.MatchingCharts
public import BerryTabor.MatchingFrame
public import Mathlib.Analysis.Convex.Measure

@[expose] public section


/-!
# Frequency extensions and finite action charts

Extend the frequency coordinates as Lipschitz functions and transport
them to the Hilbert space used for the resonant slabs. The inverse estimate
is required only on the original region. The constants for all charts in
a finite family can then be enlarged to common bounds.
-/

noncomputable section

namespace BerryTabor.Probe.Jets

open Set Filter Topology MeasureTheory
open scoped NNReal
open Rare.Box (core)

variable {d : ℕ} {f : Action d → ℝ} {S : Set (Action d)}

theorem Patch.extend (h : Patch f S) :
    ∃ (C D : ℝ≥0) (g : Action d → Action d), LipschitzWith C g ∧
      EqOn g (frequency f) S ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D * dist (g x) (g y) := by
  obtain ⟨C,D,hC,hD⟩ := h
  obtain ⟨g,hg,he⟩ := hC.extend_pi
  refine ⟨C,D,g,hg,he.symm,fun x hx y hy => ?_⟩
  rw [← he hx,← he hy]
  exact hD x hx y hy

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In particular, take e to be the canonical equivalence from
Euclidean space to the coordinates with the sup norm. -/
theorem Patch.lift (h : Patch f S) (e : E ≃L[ℝ] Action d) :
    ∃ (C D : ℝ≥0) (g : E → E), LipschitzWith C g ∧
      EqOn g (e.symm ∘ frequency f ∘ e) (e ⁻¹' S) ∧
      ∀ x ∈ e ⁻¹' S, ∀ y ∈ e ⁻¹' S, dist x y ≤ D * dist (g x) (g y) := by
  obtain ⟨C,D,g,hg,he,hd⟩ := h.extend
  let G := e.symm ∘ g ∘ e
  have ht := e.symm.lipschitzWith.comp (hg.comp e.lipschitzWith)
  let A := ‖e.symm.toContinuousLinearMap‖₊
  let B := ‖e.toContinuousLinearMap‖₊
  refine ⟨_,A * D * B,G,ht,?_,?_⟩
  · intro x hx
    exact congrArg e.symm (he hx)
  intro x hx y hy
  have hh : dist (g (e x)) (g (e y)) ≤ B * dist (G x) (G y) := by
    simpa only [G,Function.comp_apply,e.apply_symm_apply]
      using e.lipschitzWith.dist_le_mul (G x) (G y)
  calc
    dist x y ≤ A * dist (e x) (e y) := e.antilipschitz.le_mul_dist _ _
    _ ≤ A * (D * dist (g (e x)) (g (e y))) :=
      mul_le_mul_of_nonneg_left (hd _ hx _ hy) A.coe_nonneg
    _ ≤ A * (D * (B * dist (G x) (G y))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh D.coe_nonneg) A.coe_nonneg
    _ = _ := by simp only [NNReal.coe_mul,mul_assoc]

end

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype J]

theorem charts (e : E ≃L[ℝ] Action d) (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : J → Batch.Frame d) {L : ℝ} {f : J → Action d → ℝ}
    (hf : ∀ j, Patch (f j) (core (F j).lo L)) :
    ∃ D M C : ℝ, 0 < D ∧ 0 ≤ M ∧ 0 ≤ C ∧
      ∃ p : Matching.Charts E J μ D M C,
      (∀ j, p.region j = e ⁻¹' core (F j).lo L) ∧
      ∀ j, EqOn (p.ω j) (e.symm ∘ frequency (f j) ∘ e) (p.region j) := by
  let A := fun j => e ⁻¹' core (F j).lo L
  have hc (j) : IsCompact (A j) := e.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hj (j) : μ (frontier (A j)) = 0 := by
    apply Convex.addHaar_frontier
    exact (convex_Icc _ _).linear_preimage e.toLinearEquiv.toLinearMap
  choose c d' g hg he hi using fun j => (hf j).lift e
  choose m hm using fun j => (hc j).exists_bound_of_continuousOn (hg j).continuous.continuousOn
  obtain ⟨C,hC⟩ := (finite_range c).bddAbove
  obtain ⟨D,hD⟩ := (finite_range d').bddAbove
  obtain ⟨M,hM⟩ := (finite_range m).bddAbove
  refine ⟨D+1,max 0 M,C,by positivity,le_max_left _ _,C.coe_nonneg,
    ⟨A,hc,hj,g,?_,?_,?_⟩,fun _ => rfl,he⟩
  · intro j x y
    rw [← dist_eq_norm,← dist_eq_norm]
    exact ((hg j).weaken (hC (mem_range_self j))).dist_le_mul x y
  · intro j x hx
    exact (hm j x hx).trans ((hM (mem_range_self j)).trans (le_max_right _ _))
  · intro j x y hx hy
    rw [← dist_eq_norm,← dist_eq_norm]
    apply (hi j _ hx _ hy).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    exact (NNReal.coe_le_coe.mpr (hD (mem_range_self j))).trans
      (le_add_of_nonneg_right zero_le_one)

end BerryTabor.Probe.Jets
