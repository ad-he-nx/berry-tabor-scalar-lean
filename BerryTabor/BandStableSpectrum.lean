module

public import BerryTabor.BandStableLaw

@[expose] public section


/-!
# An explicit spectral law on a fixed band

The number of eigenvalues counted with multiplicity tends to infinity.
The conclusion includes an enumeration and holds for every enumeration.
-/

noncomputable section
namespace BerryTabor.Canonical.Unity.PositionAtlas
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Toroidal TorusCover
open scoped ContDiff ENNReal
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {ι : Type*}
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    (F : PositionAtlas m (n+2) I) {W : Set F.Phase}
    (T : TorusCover F.phaseVolume W F.cotangent ι)
    {k N : ℕ} (C : Coefficients F.cotangent k N)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))

theorem size_unbounded {d : ℕ} (hd : d ≠ 0) {Z : ℝ → Spectrum} {L : ℝ}
    (hp : 0 < L)
    (ht : Tendsto (fun h : ℝ => h^d * (Z h).size) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun h : ℝ => (Z h).size) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro c
  have hc : Tendsto (fun h : ℝ => h^d * c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow hd,zero_mul] using
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (tendsto_id (α := ℝ) (x := 𝓝 0))).pow d).mul_const c
  filter_upwards [hc.eventually_lt ht hp,self_mem_nhdsWithin] with h hh (hh' : 0 < h)
  exact (lt_of_mul_lt_mul_left hh (pow_pos hh' d).le).le


include ho hw hc in
theorem poisson_band (Q : (F.Phase → ℝ) → Operators m)
    (U : Set T.Variation) (hU : U ∈ 𝓝 0) {a b : ℝ} (f : F.Phase → ℝ)
    (hf : T.SmoothInvariant f) (hs : f ⁻¹' Icc a b ⊆ W)
    (hx : ∃ x, a < f x ∧ f x < b)
    (ha : ∀ v ∈ U, C.AsymptoticQuantization (f + v.val) (Q (f + v.val))) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ᵐ v ∂(ν : Measure T.Variation),
        let H := f + v.val
        let G := phaseSublevel F.phaseVolume H
        H ⁻¹' Icc a b ⊆ W ∧ 0 < F.phaseVolume (H ⁻¹' Icc a b) ∧ G a < G b ∧
        (∃ Z : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) ∧
        ∀ Z : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (Q H h) (Icc a b) (Z h)) →
          Tendsto (fun h => (Z h).size) (𝓝[>] 0) atTop ∧
          Tendsto (fun h => h^(n+2) * (Z h).size) (𝓝[>] 0) (𝓝 (G b - G a)) ∧
          (∀ u w (huw : u < w), G a ≤ u → w ≤ G b →
            Tendsto (fun h => weylOrigin G huw (Z h) (n+2) h)
              (𝓝[>] 0) (𝓝 Poisson.unitLaw)) ∧
          ∀ t : ℝ, 0 ≤ t →
            Tendsto (fun h => Gap.consecutive (Z h) G (h^(n+2)) t)
              (𝓝[>] 0) (𝓝 (Real.exp (-t))) := by
  obtain ⟨ν,K,hK,hs',hm,-,hh⟩ := F.theorem_one_band T C ho hw hc Q U hU f hf hs hx ha
  obtain ⟨x,hl,hr⟩ := hx
  have hab := (hl.trans hr).le
  refine ⟨ν,K,hK,hs',hm,?_⟩
  filter_upwards [hh] with v ht
  obtain ⟨hv,hp,-,-,-,-,hP,hS⟩ := ht
  obtain ⟨hg,hz,hp'⟩ := hP a b hab hv hp
  refine ⟨hv,hp,hg,hz,fun Z hZ => ?_⟩
  obtain ⟨hw',hs''⟩ := hS a b hab hv hp Z hZ
  exact ⟨size_unbounded (by omega) (sub_pos.mpr hg) hw',hw',hp' Z hZ,hs''⟩

end BerryTabor.Canonical.Unity.PositionAtlas
