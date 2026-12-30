module

public import BerryTabor.MatchingProjection

@[expose] public section


/-!
# Canonical profiles of regular cubes

Use the Radon–Nikodym density of the principal energy projection, choosing
a bounded version via the uniform estimate proved in MatchingProjection.
For nonregular families the default value is irrelevant, since no local
experiment has to succeed there.
-/

noncomputable section

namespace BerryTabor.Matching

open Set MeasureTheory Filter
open scoped ENNReal Topology Function

/-- A measure dominated by a finite multiple of one-dimensional volume
has a bounded everywhere-defined profile. -/
theorem exists_profile {ν : Measure ℝ} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hν : ν ≤ K • volume) :
    ∃ r : Profile, ν = volume.withDensity fun x => ENNReal.ofReal (r.r x) := by
  have hs : SigmaFinite (K • (volume : Measure ℝ)) := by
    rw [← ENNReal.coe_toNNReal hK, ← ENNReal.smul_def]
    infer_instance
  have : SigmaFinite ν := Measure.sigmaFinite_of_le _ hν
  have hD := ν.withDensity_rnDeriv_eq volume (Measure.absolutelyContinuous_of_le_smul hν)
  have he : ν.rnDeriv volume ≤ᵐ[volume] fun _ => K := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv volume)
    intro s hs' _
    rw [← withDensity_apply _ hs', hD, setLIntegral_const]
    exact hν s
  let r : Profile := {
    r := fun x => (min (ν.rnDeriv volume x) K).toReal
    measurable := ((ν.measurable_rnDeriv volume).min measurable_const).ennreal_toReal
    nonneg := fun _ => ENNReal.toReal_nonneg
    bounded := ⟨K.toReal, fun _ => ENNReal.toReal_mono hK (min_le_right _ _)⟩
  }
  refine ⟨r, hD.symm.trans (withDensity_congr_ae ?_)⟩
  filter_upwards [he] with x hx
  change _ = ENNReal.ofReal (min (ν.rnDeriv volume x) K).toReal
  rw [min_eq_left hx, ENNReal.ofReal_toReal (ne_of_lt (hx.trans_lt hK.lt_top))]

open scoped Classical in
/-- Fixed selection of a bounded version of the density, where available. -/
def projectionProfile (ν : Measure ℝ) : Profile :=
  if h : ∃ r : Profile, ν = volume.withDensity (fun x => ENNReal.ofReal (r.r x)) then
    h.choose
  else
    ⟨fun _ => 0, measurable_const, fun _ => le_rfl, ⟨0, fun _ => le_rfl⟩⟩

theorem projectionProfile_eq {ν : Measure ℝ} {K : ℝ≥0∞} (hK : K ≠ ∞) (hν : ν ≤ K • volume) :
    ν = volume.withDensity (fun x => ENNReal.ofReal ((projectionProfile ν).r x)) := by
  classical
  have h := exists_profile hK hν
  rw [projectionProfile, dite_eq_left h]
  exact h.choose_spec

variable {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : V ≃L[ℝ] (ι → ℝ)) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure V) [μ.IsAddHaarMeasure]

def cubeProfile (H : V → ℝ) {n : ℕ} (q : Fin n → CubeIndex ι) : Profile :=
  projectionProfile (actionProjection L μ H (⋃ j, cube e (q j)))

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem cubeProfile_projects {H : V → ℝ} (hH : ContDiff ℝ 1 H)
    {n : ℕ} (q : Fin n → CubeIndex ι) (hreg : ∀ j, RegularOn e H (cube e (q j))) :
    Projects L μ H (⋃ j, cube e (q j)) (cubeProfile e L μ H q).r := by
  obtain ⟨_, hk, hν⟩ := cubes_projection_bound μ e L hH q hreg
  exact projectionProfile_eq hk hν

variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ → V → ℝ}

/-- End-to-end transfer for the diagonal model, conditional on the local
cube trials. Neither densities nor any choice of charts are inputs. -/
theorem torus_from_trials (θ : ℝ → V) (hdim : 0 < Module.finrank ℝ V)
    (ht : TorusTrials e ν L θ X (fun _ q ω => cubeProfile e L μ (X ω 0) q)) :
    ∀ᵐ ω ∂ν, ∀ W : PhaseBand,
      W.ν = actionProjection L μ (X ω 0) (X ω 0 ⁻¹' Icc W.a W.b) →
      Continuous (Function.uncurry (X ω)) →
      (∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, X ω h ⁻¹' Icc W.a W.b ⊆ Metric.closedBall 0 K) →
      ContDiff ℝ 1 (X ω 0) →
      (∀ᵐ x ∂μ, X ω 0 x ∈ Icc W.a W.b → fderiv ℝ (X ω 0) x ≠ 0) →
      W.Conclusion (Module.finrank ℝ V) (gridBand L θ (X ω) (Icc W.a W.b)) := by
  filter_upwards [TorusTrials.phase e μ θ hdim ht] with ω hω
  intro W hp hc hb hH hreg
  exact hω W hp hc hb hH hreg fun _ q _ hg => cubeProfile_projects e L μ hH q hg

end BerryTabor.Matching
