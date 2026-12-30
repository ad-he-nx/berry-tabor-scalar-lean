module

public import BerryTabor.MatchingGrid

@[expose] public section


/-!
# Physical bands for diagonal action models

The spectral window cuts the **corrected** energy, while the limiting volume
uses the principal Hamiltonian. This counts all physical levels in the
window. There is no excision of resonant lattice points.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (θ : ℝ → V) (H : ℝ → V → ℝ) (J : Set ℝ)

open scoped Classical in
/-- Use an empty readout outside the regime of positive h and bounded
preimage. These exceptional h play no role in the limit. -/
def gridBand (h : ℝ) : SpectralBand where
  K := L
  energy m := H h (site L h (θ h) m)
  J := if 0 < h ∧ Bornology.IsBounded (H h ⁻¹' J) then J else ∅
  labels := if 0 < h ∧ Bornology.IsBounded (H h ⁻¹' J) then grid L h (θ h) (H h ⁻¹' J) else ∅
  mem m := by
    split_ifs with hh
    · exact mem_grid L hh.1.ne' hh.2 m
    · simp

theorem gridBand_window {h : ℝ} (hh : 0 < h) (hb : Bornology.IsBounded (H h ⁻¹' J)) :
    (gridBand L θ H J h).J = J := by
  classical
  simp [gridBand, hh, hb]

theorem gridBand_labels {h : ℝ} (hh : 0 < h) (hb : Bornology.IsBounded (H h ⁻¹' J)) :
    (gridBand L θ H J h).labels = grid L h (θ h) (H h ⁻¹' J) := by
  classical
  simp [gridBand, hh, hb]

theorem gridBand_size {h : ℝ} (hh : 0 < h) (hb : Bornology.IsBounded (H h ⁻¹' J)) :
    (gridBand L θ H J h).read.size = ((grid L h (θ h) (H h ⁻¹' J)).card : ℝ) := by
  rw [SpectralBand.read, Spectrum.size, Fintype.card_coe,
    gridBand_labels L θ H J hh hb]
  rfl

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- Weyl law through a physical energy cutoff. A compact preimage bound for
small h and a null set of principal endpoint levels suffice. -/
theorem gridBand_weyl (hc : Continuous (Function.uncurry H)) (hJ : MeasurableSet J)
    (hb : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, H h ⁻¹' J ⊆ Metric.closedBall 0 K)
    (hn : μ (H 0 ⁻¹' frontier J) = 0) :
    Weyl (Module.finrank ℝ V) (fun h => (gridBand L θ H J h).read)
      (μ.real (H 0 ⁻¹' J) / ZLattice.covolume L μ) := by
  have hc₀ : Continuous (H 0) := hc.comp (continuous_const.prodMk continuous_id)
  have he : ∀ᵐ x ∂μ, ∀ y : ℝ → V, Tendsto y (𝓝[>] 0) (𝓝 x) →
      ∀ᶠ h : ℝ in 𝓝[>] 0, (y h ∈ H h ⁻¹' J ↔ x ∈ H 0 ⁻¹' J) := by
    have hne : ∀ᵐ x ∂μ, H 0 x ∉ frontier J := by
      rw [ae_iff]
      simp only [not_not]
      exact hn
    filter_upwards [hne] with x hx
    intro y hy
    have hlim : Tendsto (fun h => H h (y h)) (𝓝[>] 0) (𝓝 (H 0 x)) :=
      (hc.tendsto (0, x)).comp ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds hy)
    by_cases hm : H 0 x ∈ J
    · have hi : H 0 x ∈ interior J := by
        by_contra hn'
        exact hx ⟨subset_closure hm, hn'⟩
      exact (hlim.eventually (mem_interior_iff_mem_nhds.mp hi)).mono fun _ hz => iff_of_true hz hm
    · have ho : H 0 x ∉ closure J := fun h => hx ⟨h, fun hi => hm (interior_subset hi)⟩
      exact (hlim.eventually (isClosed_closure.isOpen_compl.mem_nhds ho)).mono fun _ hz =>
        iff_of_false (fun h => hz (subset_closure h)) hm
  apply (tendsto_grid L μ θ (fun h => H h ⁻¹' J) (H 0 ⁻¹' J)
    (hc₀.measurable hJ) hb he).congr'
  obtain ⟨K, hK⟩ := hb
  filter_upwards [hK, self_mem_nhdsWithin] with h hh hpos
  rw [gridBand_size L θ H J hpos (Metric.isBounded_closedBall.subset hh)]

/-- A closed interval has null endpoint levels whenever the principal
energy law in the band is absolutely continuous. -/
theorem gridBand_weyl_interval {a b : ℝ}
    (hc : Continuous (Function.uncurry H))
    (hb : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, H h ⁻¹' Icc a b ⊆ Metric.closedBall 0 K)
    (ha : Measure.map (H 0) (μ.restrict (H 0 ⁻¹' Icc a b)) ≪ volume) :
    Weyl (Module.finrank ℝ V) (fun h => (gridBand L θ H (Icc a b) h).read)
      (μ.real (H 0 ⁻¹' Icc a b) / ZLattice.covolume L μ) := by
  apply gridBand_weyl L θ H (Icc a b) μ hc measurableSet_Icc hb
  have hc₀ : Continuous (H 0) := hc.comp (continuous_const.prodMk continuous_id)
  have hf : volume (frontier (Icc a b)) = 0 := by
    by_cases hab : a ≤ b
    · rw [frontier_Icc hab]
      exact (Set.finite_singleton b).insert a |>.measure_zero volume
    rw [Icc_eq_empty hab]
    simp
  have hn := ha hf
  rw [Measure.map_apply hc₀.measurable isClosed_frontier.measurableSet,
    Measure.restrict_apply (hc₀.measurable isClosed_frontier.measurableSet),
    Set.inter_eq_self_of_subset_left (Set.preimage_mono isClosed_Icc.frontier_subset)] at hn
  exact hn

end BerryTabor.Matching
