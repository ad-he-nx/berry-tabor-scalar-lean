module

public import BerryTabor.MatchingTorus
public import BerryTabor.Exhaustion

@[expose] public section


/-!
# Transfer on a flat torus from regular subregions

A deterministic theorem for a fixed realization. Given the physical
distribution of the principal Hamiltonian and local laws on a family of
subregions exhausting the band, it proves the full unfolded Laplace limit.
The assumptions include no Weyl limits, spectral matching estimates or
pointwise density comparisons. Those are deduced here.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped Topology Function

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : Measure V} [μ.IsAddHaarMeasure] {H : V → ℝ} {a b : ℝ} {s : Set V}
    {ρ : ℝ → ℝ}

/-- The density of the pushforward of action volume, in units of one
fundamental domain. -/
def ActionDensity (L : Submodule ℤ V) (μ : Measure V) (H : V → ℝ)
    (s : Set V) (a b : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ENNReal.ofReal (ZLattice.covolume L μ)⁻¹ • Measure.map H (μ.restrict s) =
    (volume.restrict (Icc a b)).withDensity (fun e => ENNReal.ofReal (ρ e))

theorem ActionDensity.absolute (d : ActionDensity L μ H s a b ρ) :
    Measure.map H (μ.restrict s) ≪ volume := by
  intro t ht
  have hw : (volume.restrict (Icc a b)).withDensity (fun e => ENNReal.ofReal (ρ e)) t = 0 :=
    (withDensity_absolutelyContinuous _ _) (le_zero_iff.mp
      ((Measure.restrict_le_self (μ := volume) (s := Icc a b) t).trans ht.le))
  rw [← d, Measure.smul_apply, smul_eq_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ZLattice.covolume_pos L μ))).ne'

theorem ActionDensity.mass (d : ActionDensity L μ H s a b ρ)
    (hc : Measurable H) (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x) :
    μ.real s / ZLattice.covolume L μ = ∫ e in Icc a b, ρ e := by
  have he := congrArg (fun ν : Measure ℝ => ν.real univ) d
  dsimp only [measureReal_def] at he
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hc MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr (ZLattice.covolume_pos L μ)).le,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at he
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hr.aestronglyMeasurable,
    div_eq_mul_inv, mul_comm]
  exact he

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology L]
    [IsZLattice ℝ L] [μ.IsAddHaarMeasure] in
theorem ActionDensity.domination {t : Set V} {σ : ℝ → ℝ}
    (d : ActionDensity L μ H s a b ρ) (e : ActionDensity L μ H t a b σ)
    (hc : Measurable H) (hr : Measurable ρ) (hn : ∀ x, 0 ≤ σ x) (hst : s ⊆ t) :
    ∀ᵐ x ∂volume.restrict (Icc a b), ρ x ≤ σ x := by
  have hd : (fun x => ENNReal.ofReal (ρ x)) ≤ᵐ[volume.restrict (Icc a b)]
      (fun x => ENNReal.ofReal (σ x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hr.ennreal_ofReal
    intro w hw _
    rw [← withDensity_apply _ hw, ← withDensity_apply _ hw, ← d, ← e,
      Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.map_mono (Measure.restrict_mono hst le_rfl) hc w) _
  exact hd.mono fun x hx => (ENNReal.ofReal_le_ofReal_iff (hn x)).mp hx

variable {Y : Type} [Fintype Y] {D M C : ℝ} {p : Charts V Y μ D M C}
    {B : Band} {r : Profile}

theorem Charts.profile_mass (hd : Pairwise (Disjoint on p.region)) (hc : Measurable H)
    (hr : ActionDensity L μ H (⋃ j, p.region j) a b r.r) :
    p.mass L = r.volumeOn a b := by
  rw [Profile.volumeOn, ← hr.mass hc r.measurable r.nonneg,
    measureReal_iUnion_fintype hd (fun j => (p.compact j).measurableSet)
      (fun j => (p.compact j).measure_lt_top.ne), Finset.sum_div]
  rfl

variable {Hh : ℝ → V → ℝ}

/-- The physical normalization coincides with the leading term of the
actual diagonal spectrum counted with multiplicity. -/
theorem ActionDensity.weyl (θ : ℝ → V) (P : Physical B a b)
    (d : ActionDensity L μ (Hh 0) (Hh 0 ⁻¹' Icc a b) a b B.ρ)
    (hc : Continuous (Function.uncurry Hh))
    (hb : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, Hh h ⁻¹' Icc a b ⊆ Metric.closedBall 0 K) :
    Weyl (Module.finrank ℝ V) (fun h => (gridBand L θ Hh (Icc a b) h).read) B.mass := by
  have hc₀ : Continuous (Hh 0) := hc.comp (continuous_const.prodMk continuous_id)
  rw [← P.total, ← d.mass hc₀.measurable B.measurable P.nonneg]
  exact gridBand_weyl_interval L θ Hh μ hc hb d.absolute

/-- A cover can be checked using only its regions, profile and principal
action mass. The full spectral transfer data are constructed from them. -/
theorem Charts.torus_covers (θ : ℝ → V) (P : Physical B a b)
    (d : ActionDensity L μ (Hh 0) (Hh 0 ⁻¹' Icc a b) a b B.ρ)
    (hc : Continuous (Function.uncurry Hh))
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, Bornology.IsBounded (Hh h ⁻¹' Icc a b))
    (hd : Pairwise (Disjoint on p.region))
    (hi : ∀ j, MapsTo (Hh 0) (p.region j) (interior (Icc a b)))
    (hr : ActionDensity L μ (Hh 0) (⋃ j, p.region j) a b r.r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hcover : B.mass - p.mass L ≤ δ) :
    Covers B a b (Module.finrank ℝ V) (p.torusSpectrum L θ Hh) r
      (gridBand L θ Hh (Icc a b)) δ := by
  have hc₀ : Continuous (Hh 0) := hc.comp (continuous_const.prodMk continuous_id)
  have hsub : (⋃ j, p.region j) ⊆ Hh 0 ⁻¹' Icc a b := by
    intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    change Hh 0 x ∈ Icc a b
    exact interior_subset (hi j hx)
  exact ⟨hr.domination d hc₀.measurable r.measurable P.nonneg hsub,
    by rwa [← Charts.profile_mass hd hc₀.measurable hr],
    p.torus_sites (Module.Free.chooseBasis ℤ L) θ Hh (Icc a b) hd hc hb hi hδ hcover⟩


/-- For the flat torus, the only statistical hypothesis is the rational
interval law of the regular chart families. The conclusion concerns the
actual, unsieved physical band of the operator. -/
theorem torus_poisson (θ : ℝ → V) (P : Physical B a b)
    (hdim : 0 < Module.finrank ℝ V)
    (d : ActionDensity L μ (Hh 0) (Hh 0 ⁻¹' Icc a b) a b B.ρ)
    (hc : Continuous (Function.uncurry Hh))
    (hb : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, Hh h ⁻¹' Icc a b ⊆ Metric.closedBall 0 K)
    (hcharts : ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (D M C : ℝ) (p : Charts V (Fin n) μ D M C)
        (r : Profile), Pairwise (Disjoint on p.region) ∧
        (∀ j, MapsTo (Hh 0) (p.region j) (interior (Icc a b))) ∧
        ActionDensity L μ (Hh 0) (⋃ j, p.region j) a b r.r ∧
        B.mass - p.mass L ≤ δ ∧
        RationalLaw (Module.finrank ℝ V) (p.torusSpectrum L θ Hh) r) :
    PoissonLimit B (Module.finrank ℝ V) (fun h => (gridBand L θ Hh (Icc a b) h).read) := by
  apply poisson_of_charts hdim P (d.weyl θ P hc hb)
  intro δ hδ
  obtain ⟨_, _, _, _, p, r, hd, hi, hr, hcover, hstat⟩ := hcharts δ hδ
  obtain ⟨_, hK⟩ := hb
  exact ⟨_, r, hstat, Charts.torus_covers θ P d hc
    (hK.mono fun _ h => Metric.isBounded_closedBall.subset h) hd hi hr hδ.le hcover⟩

end BerryTabor.Matching
