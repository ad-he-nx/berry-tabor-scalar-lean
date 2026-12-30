module

public import BerryTabor.MatchingCubes

@[expose] public section


/-!
# Countably many local experiments suffice for the diagonal torus

A nonzero differential provides a coordinate derivative bounded away from
zero on a neighborhood. Rational cubes inside those neighborhoods generate
the disjoint action covers. The local experiments are indexed independently
of the sampled Hamiltonian and must succeed only where that Hamiltonian
satisfies the corresponding derivative conditions.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter Metric
open scoped Topology Function

variable {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃L[ℝ] (ι → ℝ))

/-- The nonflatness test on a rational cube. -/
def RegularOn (H : V → ℝ) (R : Set V) : Prop :=
  ∃ (i : ι) (c : ℚ), 0 < c ∧
    ∀ x ∈ R, (c : ℝ) ≤ |fderiv ℝ H x (e.symm (Pi.basisFun ℝ ι i))|

theorem regular_neighborhood {H : V → ℝ} (hH : ContDiff ℝ 1 H) {x : V}
    (hx : fderiv ℝ H x ≠ 0) : ∃ U ∈ 𝓝 x, ∀ R ⊆ U, RegularOn e H R := by
  let B := (Pi.basisFun ℝ ι).map e.symm.toLinearEquiv
  have hn : ∃ i, fderiv ℝ H x (B i) ≠ 0 := by
    by_contra! h
    apply hx
    have hh : (fderiv ℝ H x).toLinearMap = 0 := B.ext (fun i => h i)
    exact ContinuousLinearMap.ext fun y => LinearMap.congr_fun hh y
  obtain ⟨i, hi⟩ := hn
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (abs_pos.mpr hi)
  let U := {y | (c : ℝ) < |fderiv ℝ H y (B i)|}
  have hu : U ∈ 𝓝 x :=
    (((hH.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := B i))).abs.continuousAt).eventually (lt_mem_nhds hc')
  exact ⟨U, hu, fun R hR => ⟨i, c, Rat.cast_pos.mp hc, fun y hy => (hR hy : (c : ℝ) < _).le⟩⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : Measure V} [μ.IsAddHaarMeasure] {H : ℝ → V → ℝ} {a b : ℝ} {B : Band}

theorem ActionDensity.ae_interior
    (d : ActionDensity L μ (H 0) (H 0 ⁻¹' Icc a b) a b B.ρ)
    (hc : Measurable (H 0)) :
    ∀ᵐ x ∂μ, H 0 x ∈ Icc a b → H 0 x ∈ interior (Icc a b) := by
  have hf : ∀ᵐ y ∂volume, y ∉ frontier (Icc a b) := by
    rw [ae_iff]
    simp only [not_not]
    change volume (frontier (Icc a b)) = 0
    by_cases hab : a ≤ b
    · rw [frontier_Icc hab]
      exact (Set.finite_singleton b).insert a |>.measure_zero volume
    · simp [Icc_eq_empty hab]
  have hp := (ae_map_iff hc.aemeasurable isClosed_frontier.measurableSet.compl).mp
    (d.absolute.ae_le hf)
  filter_upwards [(ae_restrict_iff' (hc measurableSet_Icc)).mp hp] with x hx
  intro h
  by_contra hn
  exact hx h ⟨subset_closure h, hn⟩

variable [Nonempty ι]

theorem cube_weyl (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure V) [μ.IsAddHaarMeasure] (θ : ℝ → V) (H : ℝ → V → ℝ)
    (n : ℕ) (q : Fin n → CubeIndex ι) :
    Weyl (Module.finrank ℝ V) (regionSpectrum L θ H (cube e ∘ q))
      (∑ j, μ.real (cube e (q j)) / ZLattice.covolume L μ) := by
  apply Tendsto.congr' _ (tendsto_finsetSum Finset.univ (fun j _ =>
    tendsto_grid_fixed L μ θ (cube_compact e (q j)).measurableSet
      (cube_compact e (q j)).isBounded (cube_jordan e μ (q j))))
  apply Eventually.of_forall
  intro h
  change _ = h ^ Module.finrank ℝ V *
    (Fintype.card (Σ j : Fin n, ↥(grid L h (θ h) (cube e (q j)))) : ℝ)
  rw [Fintype.card_sigma, Nat.cast_sum, Finset.mul_sum]
  simp only [Fintype.card_coe]

/-- From local laws on a countable supply of rational cubes to a physical
weak limit. No explicit covering or chart choice is an input. -/
theorem torus_weak_rational (θ : ℝ → V) (P : Physical B a b)
    (hdim : 0 < Module.finrank ℝ V)
    (d : ActionDensity L μ (H 0) (H 0 ⁻¹' Icc a b) a b B.ρ)
    (hc : Continuous (Function.uncurry H))
    (hb : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, H h ⁻¹' Icc a b ⊆ closedBall 0 K)
    (hH : ContDiff ℝ 1 (H 0))
    (hreg : ∀ᵐ x ∂μ, H 0 x ∈ Icc a b → fderiv ℝ (H 0) x ≠ 0)
    (hlocal : ∀ (n : ℕ) (q : Fin n → CubeIndex ι), Pairwise (Disjoint on (cube e ∘ q)) →
      (∀ j, RegularOn e (H 0) (cube e (q j))) →
      (∀ j, MapsTo (H 0) (cube e (q j)) (interior (Icc a b))) →
      ∃ r : Profile, ActionDensity L μ (H 0) (⋃ j, cube e (q j)) a b r.r ∧
        RationalLaw (Module.finrank ℝ V) (regionSpectrum L θ H (cube e ∘ q)) r) :
    WeakPoisson B (Module.finrank ℝ V) (fun h => (gridBand L θ H (Icc a b) h).read) := by
  let good (R : Set V) := (∃ i, cube e i = R) ∧ RegularOn e (H 0) R ∧
    MapsTo (H 0) R (interior (Icc a b))
  apply torus_weak_of_fine θ P hdim d hc hb good _ _ (fun _ hg => hg.2.2) (cubeRatio_pos e)
  · filter_upwards [hreg, d.ae_interior hH.continuous.measurable] with x hx hi
    intro hm
    obtain ⟨U, hU, hder⟩ := regular_neighborhood e hH (hx hm)
    apply cubes_fine
    refine ⟨U ∩ H 0 ⁻¹' interior (Icc a b),
      inter_mem hU ((isOpen_interior.preimage hH.continuous).mem_nhds (hi hm)), ?_⟩
    exact fun i hsub => ⟨⟨i, rfl⟩, hder _ (hsub.trans inter_subset_left),
      fun _ h => (hsub h).2⟩
  · intro n R hdis hg
    choose q hq using fun j => (hg j).1
    have he : cube e ∘ q = R := funext hq
    have hreg' (j) : RegularOn e (H 0) (cube e (q j)) := hq j ▸ (hg j).2.1
    have hi (j) : MapsTo (H 0) (cube e (q j)) (interior (Icc a b)) := hq j ▸ (hg j).2.2
    simpa only [hq, he] using hlocal n q (he.symm ▸ hdis) hreg' hi
  · rintro _ ⟨⟨i, rfl⟩, _⟩
    exact cube_compact _ _
  · rintro _ ⟨⟨i, rfl⟩, _⟩
    exact cube_jordan _ _ _

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ → V → ℝ} {profile : ∀ n : ℕ, (Fin n → CubeIndex ι) → Ω → Profile}

/-- Local experiments exposed on one scale. The applicability criterion
uses coordinate derivatives of the realized principal Hamiltonian. -/
def TorusTrials (ν : Measure Ω) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (θ : ℝ → V) (X : Ω → ℝ → V → ℝ)
    (profile : ∀ n : ℕ, (Fin n → CubeIndex ι) → Ω → Profile) : Prop :=
  ∀ (n : ℕ) (q : Fin n → CubeIndex ι), Pairwise (Disjoint on (cube e ∘ q)) →
    ∀ (l u : ℚ) (hlu : l < u) (p : Test), Trial ν
      (fun ω => ∀ j, RegularOn e (X ω 0) (cube e (q j))) (Module.finrank ℝ V)
      (fun ω => regionSpectrum L θ (X ω) (cube e ∘ q)) (profile n q) p
      (show (l : ℝ) < u by exact_mod_cast hlu)

/-- A single probability-one set for all rational cube families. One may
choose the physical band and its exhaustion after the realization is fixed. -/
theorem ae_torus_weak (μ : Measure V) [μ.IsAddHaarMeasure] (θ : ℝ → V)
    (hdim : 0 < Module.finrank ℝ V) (ht : TorusTrials e ν L θ X profile) :
    ∀ᵐ ω ∂ν, ∀ (B : Band) (a b : ℝ), Physical B a b →
      ActionDensity L μ (X ω 0) (X ω 0 ⁻¹' Icc a b) a b B.ρ →
      Continuous (Function.uncurry (X ω)) →
      (∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, X ω h ⁻¹' Icc a b ⊆ closedBall 0 K) →
      ContDiff ℝ 1 (X ω 0) →
      (∀ᵐ x ∂μ, X ω 0 x ∈ Icc a b → fderiv ℝ (X ω 0) x ≠ 0) →
      (∀ (n : ℕ) (q : Fin n → CubeIndex ι), Pairwise (Disjoint on (cube e ∘ q)) →
        (∀ j, RegularOn e (X ω 0) (cube e (q j))) →
        (∀ j, MapsTo (X ω 0) (cube e (q j)) (interior (Icc a b))) →
        ActionDensity L μ (X ω 0) (⋃ j, cube e (q j)) a b (profile n q ω).r) →
      WeakPoisson B (Module.finrank ℝ V) (fun h => (gridBand L θ (X ω) (Icc a b) h).read) := by
  have hall : ∀ᵐ ω ∂ν, ∀ (n : ℕ) (q : Fin n → CubeIndex ι),
      Pairwise (Disjoint on (cube e ∘ q)) →
      (∀ j, RegularOn e (X ω 0) (cube e (q j))) →
      RationalLaw (Module.finrank ℝ V) (regionSpectrum L θ (X ω) (cube e ∘ q)) (profile n q ω) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun q => ae_all_iff.mpr fun hd => ?_
    exact ae_rational_law
      (Eventually.of_forall fun ω _ => (cube_weyl e L μ θ (X ω) n q).bounded) (ht n q hd)
  filter_upwards [hall] with ω hω
  intro B a b P d hc hb hH hreg hprof
  exact torus_weak_rational e θ P hdim d hc hb hH hreg fun n q hd hg hi =>
    ⟨profile n q ω, hprof n q hd hg hi, hω n q hd hg⟩

end BerryTabor.Matching
