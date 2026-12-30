module

public import BerryTabor.MatchingMovingOperator

@[expose] public section


/-!
# Absolute Weyl unfolding with local perturbations

An almost everywhere submersion on the perturbation region controls
the two endpoints of any principal band there. For a corrected operator,
the absolute cumulative volume is always that of the principal symbol.
-/

noncomputable section

namespace BerryTabor.Batch

open MeasureTheory Set Topology Filter
open scoped ContDiff
open Rare.Box (Point partial₀)

variable {n d : ℕ} {a b : ℝ} {H : Point d → ℝ} {W : Set (Point d)}

theorem sublevel_lower_on (hf : ContDiff ℝ ∞ H) [NeZero d]
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ H x ≠ 0) (hw : H ⁻¹' {a} ⊆ W) :
    sublevel H a = volume.real (H ⁻¹' Iio a) := by
  have hh : volume (H ⁻¹' {a}) = 0 := by
    rw [← Set.inter_eq_left.mpr hw,
      ← Measure.restrict_apply (hf.continuous.measurable (measurableSet_singleton a)),
      ← Measure.map_apply hf.continuous.measurable (measurableSet_singleton a)]
    exact projection_ac_of_restrict hf hne (measure_singleton _)
  have he : ∀ᵐ x ∂volume, H x ≠ a := by
    simpa [ae_iff,Set.preimage] using hh
  apply measureReal_congr
  exact he.mono fun x hx => (show H x ≤ a ↔ H x < a from
    ⟨fun h => lt_of_le_of_ne h hx,fun h => h.le⟩)

theorem sublevel_lt_on (hf : ContDiff ℝ ∞ H) [NeZero d]
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ H x ≠ 0) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (hw : H ⁻¹' Icc a b ⊆ W) (hfin : volume (H ⁻¹' Iio a) ≠ ⊤) :
    sublevel H a < sublevel H b := by
  have h₀ : H ⁻¹' {a} ⊆ W := (preimage_mono (singleton_subset_iff.mpr
    (left_mem_Icc.mpr hab))).trans hw
  erw [sublevel_lower_on hf hne h₀,sublevel_eq hf.continuous hab hb hp hfin (right_mem_Icc.mpr hab),
    PhaseBand.top]
  exact lt_add_of_pos_right _ (energyBand H hf.continuous hab hb hp (volume.real (H ⁻¹' Iio a))).positive

theorem absoluteLaw_eq_on (hf : ContDiff ℝ ∞ H) [NeZero d]
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ H x ≠ 0) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (hw : H ⁻¹' Icc a b ⊆ W) (hfin : volume (H ⁻¹' Iio a) ≠ ⊤) (hv : sublevel H a < sublevel H b)
    {X : Spectrum} (hi : ∀ i, X.level i ∈ Icc a b) (ε : ℝ) :
    absoluteLaw H hv X ε =
      (energyBand H hf.continuous hab hb hp (volume.real (H ⁻¹' Iio a))).law X ε := by
  have h₀ : H ⁻¹' {a} ⊆ W := (preimage_mono (singleton_subset_iff.mpr
    (left_mem_Icc.mpr hab))).trans hw
  let V := energyBand H hf.continuous hab hb hp (volume.real (H ⁻¹' Iio a))
  have hor : (⟨uniformBand (sublevel H a) (sublevel H b),
      (Band.physical hv).prob⟩ : ProbabilityMeasure ℝ) = V.origins := by
    apply Subtype.ext
    change uniformBand (sublevel H a) (sublevel H b) = uniformBand V.offset (V.offset+V.mass)
    erw [sublevel_lower_on hf hne h₀,sublevel_eq hf.continuous hab hb hp hfin (right_mem_Icc.mpr hab),
      PhaseBand.top]
    rfl
  have he : Counting.translate X (sublevel H) ε = Counting.translate X V.F ε := by
    funext y
    have hh : (fun i => (sublevel H (X.level i) - y) / ε) =
        fun i => (V.F (X.level i) - y) / ε := by
      funext i
      rw [sublevel_eq hf.continuous hab hb hp hfin (hi i)]
    unfold Counting.translate
    congr 1
  unfold absoluteLaw PhaseBand.law
  rw [hor,he]

theorem Moving.absolute_poisson {P : ℝ → Point (n+2) → ℝ} {K W : Set (Point (n+2))}
    (hf : ContDiff ℝ ∞ (Function.uncurry P))
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ (P 0) x ≠ 0) (hs : Moving.OnFrames W P)
    (hab : a ≤ b) (hb : IsCompact (P 0 ⁻¹' Icc a b))
    (hp : 0 < volume.real (P 0 ⁻¹' Icc a b)) (hw : P 0 ⁻¹' Icc a b ⊆ W)
    (hfin : volume (P 0 ⁻¹' Iio a) ≠ ⊤)
    (hK : Bornology.IsBounded K) (hD : ∀ᶠ h : ℝ in 𝓝[>] 0, P h ⁻¹' Icc a b ⊆ K)
    (u : ℝ → Point (n+2)) {Y : ℝ → Spectrum} (hy : Moving.Readout P u a b Y) :
    Tendsto (fun h => absoluteLaw (P 0)
      (sublevel_lt_on (hf.comp (contDiff_const.prodMk contDiff_id)) hne hab hb hp hw hfin)
      (Y h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  have hf₀ : ContDiff ℝ ∞ (P 0) := hf.comp (contDiff_const.prodMk contDiff_id)
  apply (Moving.quantum_poisson hf hne hs hab hb hp hw hK hD
    (volume.real (P 0 ⁻¹' Iio a)) u hy).congr'
  filter_upwards [hy] with h hh
  exact (absoluteLaw_eq_on hf₀ hne hab hb hp hw hfin _ hh.1 _).symm

theorem absolute_poisson_on {H : Point (n+2) → ℝ} {W : Set (Point (n+2))}
    (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume.restrict W, partial₀ H x ≠ 0) (hs : AllOn W H)
    (hab : a ≤ b) (hb : IsCompact (H ⁻¹' Icc a b))
    (hp : 0 < volume.real (H ⁻¹' Icc a b)) (hw : H ⁻¹' Icc a b ⊆ W)
    (hfin : volume (H ⁻¹' Iio a) ≠ ⊤)
    (u : ℝ → Point (n+2)) {Y : ℝ → Spectrum} (hy : QuantumReadout H u a b Y) :
    Tendsto (fun h => absoluteLaw H (sublevel_lt_on hf hne hab hb hp hw hfin)
      (Y h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) :=
  Moving.absolute_poisson (P := fun _ => H) (hf.comp contDiff_snd) hne (hs.frames hf)
    hab hb hp hw hfin hb.isBounded (.of_forall fun _ => Subset.rfl) u hy

end BerryTabor.Batch
