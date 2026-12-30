module

public import BerryTabor.MatchingGrid

@[expose] public section


/-!
# Compact action regions and the band interior

This module constructs the entire finite atlas, including its counting law,
from a finite family of compact Jordan regions and frequencies on actions.
It proves the uniform band-interior condition on the sampled energies from
joint continuity in the action and semiclassical parameters.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- Compact containment of principal energies in an open band persists for
all shifted grids and for an additional energy error of size h^(d+1). -/
theorem compact_interior (d : ℕ) {s : Set V} (hs : IsCompact s) {J : Set ℝ}
    (H : ℝ → V → ℝ) (hc : Continuous (Function.uncurry H))
    (hi : MapsTo (H 0) s (interior J)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ s, ∀ y, |H h x - y| ≤ h ^ (d + 1) → y ∈ J := by
  let F : (ℝ × ℝ) × V → ℝ := fun q => H q.1.1 q.2 - q.1.2
  have hF : Continuous F :=
    (hc.comp ((continuous_fst.fst).prodMk continuous_snd)).sub continuous_fst.snd
  have hsub : ({(0, 0)} : Set (ℝ × ℝ)) ×ˢ s ⊆ F ⁻¹' interior J := by
    rintro ⟨⟨a, b⟩, x⟩ ⟨hab, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, b) = (0, 0) from hab)
    simpa [F] using hi hx
  obtain ⟨u, v, hu, _, h₀, hv, hpart⟩ := generalized_tube_lemma isCompact_singleton hs
    (isOpen_interior.preimage hF) hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu _ (h₀ (mem_singleton _))
  have hl : Tendsto (fun h : ℝ => h ^ (d + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ)))).pow (d + 1)
  filter_upwards [self_mem_nhdsWithin, hl.eventually (gt_mem_nhds hr),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with h hpos hr' hh x hx y hy
  have hu' : (h, H h x - y) ∈ u := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right,
      Real.norm_of_nonneg (le_of_lt hpos), Real.norm_eq_abs]
    exact max_lt hh (hy.trans_lt hr')
  have hm : H h x - (H h x - y) ∈ interior J :=
    hpart (show ((h, H h x - y), x) ∈ u ×ˢ v from ⟨hu', hv hx⟩)
  simpa only [sub_sub_cancel] using interior_subset hm

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Geometry specified on full regions, independent of h. The frequency
extension beyond the region need only satisfy the forward Lipschitz bound. -/
structure Charts (V J : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (D M C : ℝ) where
  region : J → Set V
  compact : ∀ j, IsCompact (region j)
  jordan : ∀ j, μ (frontier (region j)) = 0
  ω : J → V → V
  lip : ∀ j x y, ‖ω j x - ω j y‖ ≤ C * ‖x - y‖
  bound : ∀ j x, x ∈ region j → ‖ω j x‖ ≤ M
  inverse : ∀ j x y, x ∈ region j → y ∈ region j →
    ‖x - y‖ ≤ D * ‖ω j x - ω j y‖

namespace Charts

variable {J : Type} [Fintype J] {μ : Measure V} [μ.IsAddHaarMeasure] {D M C : ℝ}
    (p : Charts V J μ D M C) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (θ : ℝ → J → V) (H : ℝ → J → V → ℝ)

/-- The disjoint union keeps separate chart labels even when energies coincide. -/
def spectrum (h : ℝ) : Spectrum :=
  ⟨Σ j : J, ↥(grid L h (θ h j) (p.region j)), inferInstance,
    fun i => H h i.1 (site L h (θ h i.1) i.2.val)⟩

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- All sampled actions lie in their prescribed regions. -/
theorem action_mem {h : ℝ} (hh : 0 < h) (i : (p.spectrum L θ H h).Label) :
    site L h (θ h i.1) i.2.val ∈ p.region i.1 :=
  (mem_grid L hh.ne' (p.compact i.1).isBounded _).mp i.2.property

/-- An atlas built without any further estimates at individual sites. -/
def atlas (h : ℝ) (hh : 0 < h) : Atlas L (p.spectrum L θ H h).Label J h D M C where
  chart i := i.1
  lattice i := i.2.val
  unique := by
    rintro ⟨j, x⟩ ⟨k, y⟩ hxy
    obtain ⟨rfl, hval⟩ := Prod.mk.inj hxy
    exact congrArg (Sigma.mk j) (Subtype.ext hval)
  shift := θ h
  ω := p.ω
  lip := p.lip
  bound i := p.bound _ _ (p.action_mem L θ H hh i)
  inverse i i' j hi hi' := by
    apply p.inverse
    · subst j
      exact p.action_mem L θ H hh i
    · subst j
      rw [← hi']
      exact p.action_mem L θ H hh i'

def mass := ∑ j, μ.real (p.region j) / ZLattice.covolume L μ

/-- Counting in model space with arbitrary, even discontinuous, flat shifts. -/
theorem weyl : Weyl (Module.finrank ℝ V) (p.spectrum L θ H) (p.mass L) := by
  apply Tendsto.congr' _ (tendsto_finsetSum Finset.univ (fun j _ =>
    tendsto_grid_fixed L μ (fun h => θ h j) (p.compact j).measurableSet
      (p.compact j).isBounded (p.jordan j)))
  apply Eventually.of_forall
  intro h
  change _ = h ^ Module.finrank ℝ V *
    (Fintype.card (Σ j : J, ↥(grid L h (θ h j) (p.region j))) : ℝ)
  rw [Fintype.card_sigma, Nat.cast_sum, Finset.mul_sum]
  simp only [Fintype.card_coe]

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- Interior eligibility holds simultaneously for every sampled label. -/
theorem interior_all (d : ℕ) {A : Set ℝ}
    (hc : ∀ j, Continuous (fun q : ℝ × V => H q.1 j q.2))
    (hi : ∀ j, MapsTo (H 0 j) (p.region j) (interior A)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : (p.spectrum L θ H h).Label,
      ∀ y, |(p.spectrum L θ H h).level i - y| ≤ h ^ (d + 1) → y ∈ A := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j, ∀ x ∈ p.region j,
      ∀ y, |H h j x - y| ≤ h ^ (d + 1) → y ∈ A :=
    eventually_all.mpr fun j =>
      compact_interior d (p.compact j) (fun h => H h j) (hc j) (hi j)
  filter_upwards [he, self_mem_nhdsWithin] with h hh hpos i
  exact hh _ _ (p.action_mem L θ H hpos i)

end Charts

end BerryTabor.Matching
