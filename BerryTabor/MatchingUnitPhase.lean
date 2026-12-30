module

public import BerryTabor.MatchingUnit
public import BerryTabor.MatchingUnitProfile

@[expose] public section


/-!
# Unfolded laws on the full action cube

The phase measure is the pushforward of ordinary Lebesgue volume. The
unfolding is the exact cumulative volume, and the origins are uniform on
the unit interval. The result holds along every shift path for which
the rational-interval law has been established.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Topology Filter

namespace PhaseBand

/-- A rational-interval law for the full spectrum suffices on every
physical energy band of positive measure for the given profile. -/
theorem law_of_rational (V : PhaseBand) {d : ℕ} (hd : 0 < d)
    {r : Profile} {Y : ℝ → Spectrum} (hb : BoundedMass d Y)
    (hν : V.ν = (volume.withDensity fun x => ENNReal.ofReal (r.r x)).restrict (Icc V.a V.b))
    (hl : RationalLaw d Y r) :
    Tendsto (fun h => V.law (Y h) (h^d)) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ x in s ∩ Icc V.a V.b, r.r x) = V.ν.real s := by
    rw [hν, measureReal_restrict_apply hs, measureReal_def,
      withDensity_apply _ (hs.inter measurableSet_Icc),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall r.nonneg)
        r.measurable.aestronglyMeasurable]
  have hmass : r.volumeOn V.a V.b = V.mass := by
    simpa [Profile.volumeOn, mass] using he univ MeasurableSet.univ
  have hsub : V.Subvolume r := fun s hs => (he s hs).le
  have ha : V.ν ≪ volume := V.ac (fun _ hδ => ⟨r,hsub,by rw [hmass,sub_self]; exact hδ.le⟩)
  let B := (V.cumulative ha).band
  have hB : B.mass = V.mass := by
    change V.F V.b - V.F V.a = _
    rw [V.bottom ha, V.top, add_sub_cancel_left]
  have hP : Physical B V.a V.b := (V.cumulative ha).physical
  have hlim : PoissonLimit B d Y := by
    apply poissonLimit_of_approximations B hd hb
    intro p δ hδ
    let m (h : ℝ) : Coupling (Y h) (Y h) :=
      ⟨(Y h).Label,inferInstance,Function.Embedding.refl _,Function.Embedding.refl _⟩
    refine ⟨Y,m,mixture B V.a V.b p r,?_,hP.model hl hb p,?_⟩
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      constructor
      · intro j
        change |(Y h).level j - (Y h).level j| ≤ _
        rw [sub_self,abs_zero]
        positivity
      · have hm : (m h).size = (Y h).size := rfl
        rw [Coupling.defect,hm,sub_self,add_zero,mul_zero]
        exact hδ.le
    · apply (hP.mixture_error p (V.dominates ha hsub)).trans
      rw [hB,hmass,sub_self,mul_zero]
      exact hδ.le
  have hor : V.origins = B.origins := by
    apply Subtype.ext
    change uniformBand V.offset (V.offset + V.mass) = uniformBand (V.F V.a) (V.F V.b)
    rw [V.bottom ha,V.top]
  unfold law
  rw [hor]
  exact hlim.weak

end PhaseBand

namespace Rare.Box.UnitGrid

variable {d : ℕ}

theorem projection_mass (H : Point d → ℝ) (hf : Continuous H) :
    ((volume.restrict (core 0 1)).map H).real univ = 1 := by
  rw [measureReal_def,Measure.map_apply hf.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, ← measureReal_def,
    core_volume _ zero_le_one, one_pow]

theorem in_range {H : Point d → ℝ} (hf : Continuous H) {x : Point d} (hx : x ∈ core 0 1) :
    H x ∈ Icc (sInf (H '' core 0 1)) (sSup (H '' core 0 1)) := by
  have hc : IsCompact (H '' core 0 1) := isCompact_Icc.image hf
  exact ⟨csInf_le hc.bddBelow ⟨x,hx,rfl⟩,le_csSup hc.bddAbove ⟨x,hx,rfl⟩⟩

/-- The full spectral range with no additional energy cutoff. -/
def phase (H : Point d → ℝ) (hf : Continuous H) : PhaseBand where
  a := sInf (H '' core 0 1)
  b := sSup (H '' core 0 1)
  ab := by
    have hz : (0 : Point d) ∈ core 0 1 :=
      ⟨le_rfl,fun _ => by simp [shift]⟩
    exact (in_range hf hz).1.trans (in_range hf hz).2
  offset := 0
  ν := (volume.restrict (core 0 1)).map H
  finite := by
    have : IsFiniteMeasure (volume.restrict (core (0 : Point d) 1)) :=
      isFiniteMeasure_restrict.mpr (core_finite _ _).ne
    infer_instance
  positive := by rw [projection_mass H hf]; exact zero_lt_one
  support := by
    apply (ae_map_iff hf.measurable.aemeasurable
      (p := fun e => e ∈ Icc (sInf (H '' core 0 1)) (sSup (H '' core 0 1))) measurableSet_Icc).mpr
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx => in_range hf hx

theorem phase_mass (H : Point d → ℝ) (hf : Continuous H) : (phase H hf).mass = 1 :=
  projection_mass H hf

theorem phase_origins (H : Point d → ℝ) (hf : Continuous H) :
    ((phase H hf).origins : Measure ℝ) = uniformBand 0 1 := by
  change uniformBand 0 (0+(phase H hf).mass) = _
  rw [phase_mass,zero_add]

theorem phase_unfolding (H : Point d → ℝ) (hf : Continuous H) (x : ℝ) :
    (phase H hf).F x = volume.real (H ⁻¹' Iic x ∩ core 0 1) := by
  change 0 + ((volume.restrict (core 0 1)).map H).real (Iic x) = _
  rw [zero_add, measureReal_def, Measure.map_apply hf.measurable measurableSet_Iic,
    Measure.restrict_apply (hf.measurable measurableSet_Iic)]
  rfl

theorem poisson {H : Point d → ℝ} {r : Profile} (hd : 0 < d) (hf : Continuous H)
    (hp : (volume.restrict (core 0 1)).map H =
      volume.withDensity fun x => ENNReal.ofReal (r.r x))
    (s : ℝ → Shift d) (hl : RationalLaw d (fun h => spectrum H h (s h)) r) :
    Tendsto (fun h => (phase H hf).law (spectrum H h (s h)) (h^d))
      (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  apply (phase H hf).law_of_rational hd (weyl H s).bounded _ hl
  rw [← hp]
  exact (Measure.restrict_eq_self_of_ae_mem (phase H hf).support).symm

end Rare.Box.UnitGrid
end BerryTabor
