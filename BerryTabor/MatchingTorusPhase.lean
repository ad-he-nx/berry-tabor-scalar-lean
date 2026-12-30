module

public import BerryTabor.MatchingTorusTrials
public import BerryTabor.ChartModel

@[expose] public section


/-!
# The Liouville unfolding for diagonal torus quantization

The measure on the physical band is the normalized pushforward of action
volume. Absolute continuity follows from the local projection identities
on regular cubes and the almost-everywhere nonvanishing differential,
including at both ends of the band. The final statement uses the actual
cumulative volume as unfolding.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter Metric
open scoped Topology Function

variable {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃L[ℝ] (ι → ℝ))

theorem cube_inside {x : V} {U : Set V} (hu : U ∈ 𝓝 x) :
    ∃ i, x ∈ cube e i ∧ cube e i ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.symm.continuous.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (e.symm (e x)) by simpa using hu))
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (half_pos hr)
  have hden : DenseRange (fun q : ι → ℚ => fun j => (q j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hden.exists_dist_lt (e x) ht
  let z : ι → ℝ := fun j => (q j : ℝ)
  refine ⟨(q, ⟨t, Rat.cast_pos.mp ht⟩), mem_closedBall.mpr hq.le, ?_⟩
  intro y hy
  have hy' : dist (e y) z ≤ t := mem_closedBall.mp hy
  have hx' : dist z (e x) < t := (dist_comm _ _).trans_lt hq
  have hxy : dist (e y) (e x) ≤ r := (dist_triangle _ z _).trans (by linarith)
  have hu' : e.symm (e y) ∈ U := hball (mem_closedBall.mpr hxy)
  rwa [e.symm_apply_apply] at hu'

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : Measure V} [μ.IsAddHaarMeasure] {H : V → ℝ} {a b : ℝ}
    {ρ : ℝ → ℝ} {s : Set V}

/-- Action volume in lattice units, projected to the energy axis. -/
def actionProjection (L : Submodule ℤ V) (μ : Measure V) (H : V → ℝ) (s : Set V) :=
  ENNReal.ofReal (ZLattice.covolume L μ)⁻¹ • Measure.map H (μ.restrict s)

/-- A profile identity on the full real axis. -/
def Projects (L : Submodule ℤ V) (μ : Measure V) (H : V → ℝ) (s : Set V) (ρ : ℝ → ℝ) :=
  actionProjection L μ H s = volume.withDensity fun x => ENNReal.ofReal (ρ x)

omit [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology L] [IsZLattice ℝ L]
    [μ.IsAddHaarMeasure] [InnerProductSpace ℝ V] in
theorem Projects.in_band (h : Projects L μ H s ρ) (hc : Measurable H)
    (hi : MapsTo H s (Icc a b)) : ActionDensity L μ H s a b ρ := by
  rw [ActionDensity, ← restrict_withDensity measurableSet_Icc, ← h, actionProjection,
    Measure.restrict_smul, Measure.restrict_map hc measurableSet_Icc,
    Measure.restrict_restrict (hc measurableSet_Icc),
    inter_eq_self_of_subset_right (show s ⊆ H ⁻¹' Icc a b from hi)]

theorem Projects.absolute (h : Projects L μ H s ρ) :
    Measure.map H (μ.restrict s) ≪ volume := by
  intro t ht
  have hw : (volume.withDensity (fun e => ENNReal.ofReal (ρ e))) t = 0 :=
    (withDensity_absolutelyContinuous _ _) ht
  rw [← h, actionProjection, Measure.smul_apply, smul_eq_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ZLattice.covolume_pos L μ))).ne'

omit [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
/-- Countably many local absolute continuity statements imply the physical
one. The hypotheses only concern cubes passing the nonflatness test. -/
theorem projection_absolute (L : Submodule ℤ V) (hH : ContDiff ℝ 1 H)
    (hreg : ∀ᵐ x ∂μ, x ∈ s → fderiv ℝ H x ≠ 0)
    (hloc : ∀ i, RegularOn e H (cube e i) → Measure.map H (μ.restrict (cube e i)) ≪ volume) :
    actionProjection L μ H s ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro t ht hn
  have hall : ∀ᵐ x ∂μ, ∀ i, RegularOn e H (cube e i) → x ∈ cube e i → H x ∉ t := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    apply (ae_restrict_iff' (cube_compact e i).measurableSet).mp
    rw [ae_iff]
    simp only [not_not]
    have h := hloc i hi hn
    rw [Measure.map_apply hH.continuous.measurable ht] at h
    exact h
  have hae : ∀ᵐ x ∂μ, x ∈ s → H x ∉ t := by
    filter_upwards [hall, hreg] with x hx hgood hxs
    obtain ⟨U, hU, hder⟩ := regular_neighborhood e hH (hgood hxs)
    obtain ⟨i, hi, hsub⟩ := cube_inside e hU
    exact hx i (hder _ hsub) hi
  rw [actionProjection, Measure.smul_apply, Measure.map_apply hH.continuous.measurable ht,
    Measure.restrict_apply (hH.continuous.measurable ht)]
  have he : μ (H ⁻¹' t ∩ s) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    exact fun _ hx h => h hx.2 hx.1
  simp [he]

omit [FiniteDimensional ℝ V] [BorelSpace V] [DiscreteTopology L] [IsZLattice ℝ L]
    [μ.IsAddHaarMeasure] [InnerProductSpace ℝ V] in
theorem phase_density {W : PhaseBand}
    (hp : W.ν = actionProjection L μ H (H ⁻¹' Icc W.a W.b)) (ha : W.ν ≪ volume) :
    ActionDensity L μ H (H ⁻¹' Icc W.a W.b) W.a W.b W.ρ := by
  change actionProjection _ _ _ _ = _
  rw [← hp, ← restrict_withDensity measurableSet_Icc]
  have h : (fun x => ENNReal.ofReal (W.ρ x)) =ᵐ[volume] W.ν.rnDeriv volume :=
    (W.ν.rnDeriv_lt_top volume).mono fun _ he => ENNReal.ofReal_toReal he.ne
  rw [withDensity_congr_ae h, Measure.withDensity_rnDeriv_eq _ _ ha,
    Measure.restrict_eq_self_of_ae_mem W.support]

variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ → V → ℝ} {profile : ∀ n : ℕ, (Fin n → CubeIndex ι) → Ω → Profile}

/-- Conditional Berry–Tabor theorem for a diagonal torus family, with
unfolding and origin law given by the actual principal Liouville volume.
The probabilistic inputs are the local trials. The profile identities
concern only projections of principal action volume. -/
theorem TorusTrials.phase (μ : Measure V) [μ.IsAddHaarMeasure] (θ : ℝ → V)
    (hdim : 0 < Module.finrank ℝ V) (ht : TorusTrials e ν L θ X profile) :
    ∀ᵐ ω ∂ν, ∀ W : PhaseBand,
      W.ν = actionProjection L μ (X ω 0) (X ω 0 ⁻¹' Icc W.a W.b) →
      Continuous (Function.uncurry (X ω)) →
      (∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, X ω h ⁻¹' Icc W.a W.b ⊆ closedBall 0 K) →
      ContDiff ℝ 1 (X ω 0) →
      (∀ᵐ x ∂μ, X ω 0 x ∈ Icc W.a W.b → fderiv ℝ (X ω 0) x ≠ 0) →
      (∀ (n : ℕ) (q : Fin n → CubeIndex ι), Pairwise (Disjoint on (cube e ∘ q)) →
        (∀ j, RegularOn e (X ω 0) (cube e (q j))) →
        Projects L μ (X ω 0) (⋃ j, cube e (q j)) (profile n q ω).r) →
      W.Conclusion (Module.finrank ℝ V) (gridBand L θ (X ω) (Icc W.a W.b)) := by
  filter_upwards [ae_torus_weak e μ θ hdim ht] with ω hω
  intro W hp hc hb hH hreg hprof
  have ha : W.ν ≪ volume := by
    rw [hp]
    apply projection_absolute e L hH hreg
    intro i hi
    have h := hprof 1 (fun _ => i) (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => hi)
    rw [iUnion_const] at h
    exact h.absolute
  apply W.conclusion_of_weak ha
  apply hω _ _ _ (W.cumulative ha).physical (phase_density hp ha) hc hb hH hreg
  intro n q hd hg hi
  apply (hprof n q hd hg).in_band hH.continuous.measurable
  intro x hx
  obtain ⟨j, hx⟩ := mem_iUnion.mp hx
  exact interior_subset (hi j hx)

end BerryTabor.Matching
