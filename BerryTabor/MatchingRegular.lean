module

public import BerryTabor.MatchingLimit
public import BerryTabor.MatchingVitali
public import BerryTabor.ProcessLaw

@[expose] public section


/-!
# A weak limit from local laws on a fine family

No lower bound on the measure covered by any particular finite
family of subregions is assumed. The only geometric covering hypothesis
is the availability, at almost every action, of arbitrarily small
admissible regions of bounded eccentricity. Vitali's theorem extracts the
finite disjoint approximations needed by spectral transfer.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped Topology Function

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem bound_regions {n : ℕ} {R : Fin n → Set V} (hR : ∀ i, IsCompact (R i)) :
    ∃ M : ℝ, ∀ i x, x ∈ R i → ‖x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_iUnion hR).isBounded.exists_norm_le
  exact ⟨M, fun i x hx => hM _ (mem_iUnion.mpr ⟨i, hx⟩)⟩

/-- Only the regions of this atlas are used. In the exact diagonal case
the identity coordinate map is a placeholder for the frequency estimates,
which the proof of exact matching never calls. -/
private def plainCharts (μ : Measure V) {n : ℕ} (R : Fin n → Set V)
    (hR : ∀ j, IsCompact (R j)) (hj : ∀ j, μ (frontier (R j)) = 0) :
    Charts V (Fin n) μ 1 (bound_regions hR).choose 1 where
  region := R
  compact := hR
  jordan := hj
  ω _ := id
  lip _ _ _ := by simp
  bound := (bound_regions hR).choose_spec
  inverse _ _ _ _ _ := by simp

/-- The diagonal levels restricted to a finite family of action regions. -/
def regionSpectrum (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (θ : ℝ → V) (H : ℝ → V → ℝ) {n : ℕ} (R : Fin n → Set V) (h : ℝ) : Spectrum :=
  ⟨Σ j : Fin n, ↥(grid L h (θ h) (R j)), inferInstance,
    fun i => H h (site L h (θ h) i.2.val)⟩

variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : Measure V} [μ.IsAddHaarMeasure] {H : ℝ → V → ℝ}
    {B : Band} {a b : ℝ}

theorem ActionDensity.finite (P : Physical B a b)
    (d : ActionDensity L μ (H 0) (H 0 ⁻¹' Icc a b) a b B.ρ)
    (hc : Continuous (Function.uncurry H)) :
    μ (H 0 ⁻¹' Icc a b) ≠ ⊤ := by
  have hc₀ : Continuous (H 0) := hc.comp (continuous_const.prodMk continuous_id)
  have he := d.mass hc₀.measurable B.measurable P.nonneg
  intro hi
  rw [P.total, measureReal_def, hi, ENNReal.toReal_top, zero_div] at he
  exact B.mass_pos.ne he

/-- The geometric and local statistical hypotheses giving a physical weak
Poisson limit for diagonal torus quantization. -/
theorem torus_weak_of_fine (θ : ℝ → V) (P : Physical B a b)
    (hdim : 0 < Module.finrank ℝ V)
    (d : ActionDensity L μ (H 0) (H 0 ⁻¹' Icc a b) a b B.ρ)
    (hc : Continuous (Function.uncurry H))
    (hb : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, H h ⁻¹' Icc a b ⊆ Metric.closedBall 0 K)
    (good : Set V → Prop) (hcomp : ∀ R, good R → IsCompact R)
    (hj : ∀ R, good R → μ (frontier R) = 0)
    (hi : ∀ R, good R → MapsTo (H 0) R (interior (Icc a b)))
    {C : ℝ} (hC : 0 < C)
    (hf : ∀ᵐ x ∂μ, H 0 x ∈ Icc a b → FineAt good C x)
    (hlocal : ∀ (n : ℕ) (R : Fin n → Set V), Pairwise (Disjoint on R) →
      (∀ j, good (R j)) → ∃ r : Profile,
        ActionDensity L μ (H 0) (⋃ j, R j) a b r.r ∧
        RationalLaw (Module.finrank ℝ V) (regionSpectrum L θ H R) r) :
    WeakPoisson B (Module.finrank ℝ V) (fun h => (gridBand L θ H (Icc a b) h).read) := by
  apply PoissonLimit.weak
  apply torus_poisson θ P hdim d hc hb
  intro δ hδ
  have hsub (R) (hg : good R) : R ⊆ H 0 ⁻¹' Icc a b := by
    intro x hx
    change H 0 x ∈ Icc a b
    exact interior_subset (hi _ hg hx)
  obtain ⟨n, R, hd, hg, hmass⟩ := finite_cover μ _ (d.finite P hc) good hsub hC hf
    (mul_pos hδ (ZLattice.covolume_pos L μ))
  let p := plainCharts μ R (fun j => hcomp _ (hg j)) (fun j => hj _ (hg j))
  obtain ⟨r, hr, hstat⟩ := hlocal n R hd hg
  refine ⟨n, _, _, _, p, r, hd, fun j => hi _ (hg j), hr, ?_, hstat⟩
  have hc₀ : Continuous (H 0) := hc.comp (continuous_const.prodMk continuous_id)
  rw [← P.total, ← d.mass hc₀.measurable B.measurable P.nonneg,
    Charts.profile_mass (p := p) hd hc₀.measurable hr, Profile.volumeOn,
    ← hr.mass hc₀.measurable r.measurable r.nonneg, ← sub_div]
  exact ((div_lt_iff₀ (ZLattice.covolume_pos L μ)).mpr hmass).le

end BerryTabor.Matching
