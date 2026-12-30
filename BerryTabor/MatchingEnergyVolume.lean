module

public import BerryTabor.MatchingEnergyOperator

@[expose] public section


/-!
# Absolute Weyl unfolding

If the phase volume below the energy band is finite, then the cumulative
volume V(E) of the entire sublevel set may be used directly, with uniform
origins on [V(a),V(b)]. This reformulation uses only observable eigenvalues
in the band.
-/

noncomputable section

namespace BerryTabor.Batch

open MeasureTheory Set Topology Filter
open scoped ContDiff
open Rare.Box (Point partial₀)

variable {n d : ℕ} {a b : ℝ} {H : Point d → ℝ}

def sublevel (H : Point d → ℝ) (x : ℝ) := volume.real (H ⁻¹' Iic x)

theorem sublevel_eq (hf : Continuous H) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (hfin : volume (H ⁻¹' Iio a) ≠ ⊤) {x : ℝ} (hx : x ∈ Icc a b) :
    sublevel H x = (energyBand H hf hab hb hp (volume.real (H ⁻¹' Iio a))).F x := by
  have he : H ⁻¹' Iic x = (H ⁻¹' Iio a) ∪ (H ⁻¹' (Iic x ∩ Icc a b)) := by
    ext y
    simp only [mem_preimage,mem_Iic,mem_union,mem_Iio,mem_inter_iff,mem_Icc]
    exact ⟨fun h => (lt_or_ge (H y) a).imp_right fun ha => ⟨h,ha,h.trans hx.2⟩,
      fun h => h.elim (fun h' => h'.le.trans hx.1) And.left⟩
  have hd : Disjoint (H ⁻¹' Iio a) (H ⁻¹' (Iic x ∩ Icc a b)) :=
    disjoint_left.mpr fun _ hy hz => (not_lt_of_ge hz.2.1) hy
  rw [energyBand_unfolding,sublevel,he,measureReal_union hd
    (hf.measurable (measurableSet_Iic.inter measurableSet_Icc)) hfin
      (measure_ne_top_of_subset (preimage_mono inter_subset_right) hb.measure_lt_top.ne)]

theorem sublevel_lower (hf : ContDiff ℝ ∞ H) [NeZero d]
    (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) (a : ℝ) :
    sublevel H a = volume.real (H ⁻¹' Iio a) := by
  have hh : volume (H ⁻¹' {a}) = 0 := by
    rw [← Measure.map_apply hf.continuous.measurable (measurableSet_singleton a)]
    exact projection_ac hf hne (measure_singleton _)
  have he : ∀ᵐ x ∂volume, H x ≠ a := by
    simpa [ae_iff,Set.preimage] using hh
  apply measureReal_congr
  exact he.mono fun x hx => (show H x ≤ a ↔ H x < a from
    ⟨fun h => lt_of_le_of_ne h hx,fun h => h.le⟩)

def absoluteLaw (H : Point d → ℝ) (hv : sublevel H a < sublevel H b)
    (X : Spectrum) (ε : ℝ) : ProbabilityMeasure Counting :=
  ProbabilityMeasure.map (⟨uniformBand (sublevel H a) (sublevel H b),
    (Band.physical hv).prob⟩ : ProbabilityMeasure ℝ)
      (Counting.translate X (sublevel H) ε)

theorem sublevel_lt (hf : ContDiff ℝ ∞ H) [NeZero d]
    (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (hfin : volume (H ⁻¹' Iio a) ≠ ⊤) :
    sublevel H a < sublevel H b := by
  erw [sublevel_lower hf hne,sublevel_eq hf.continuous hab hb hp hfin (right_mem_Icc.mpr hab),
    PhaseBand.top]
  exact lt_add_of_pos_right _ (energyBand H hf.continuous hab hb hp (volume.real (H ⁻¹' Iio a))).positive

theorem absoluteLaw_eq (hf : ContDiff ℝ ∞ H) [NeZero d]
    (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (hfin : volume (H ⁻¹' Iio a) ≠ ⊤) (hv : sublevel H a < sublevel H b)
    {X : Spectrum} (hi : ∀ i, X.level i ∈ Icc a b) (ε : ℝ) :
    absoluteLaw H hv X ε =
      (energyBand H hf.continuous hab hb hp (volume.real (H ⁻¹' Iio a))).law X ε := by
  let V := energyBand H hf.continuous hab hb hp (volume.real (H ⁻¹' Iio a))
  have hor : (⟨uniformBand (sublevel H a) (sublevel H b),
      (Band.physical hv).prob⟩ : ProbabilityMeasure ℝ) = V.origins := by
    apply Subtype.ext
    change uniformBand (sublevel H a) (sublevel H b) = uniformBand V.offset (V.offset+V.mass)
    erw [sublevel_lower hf hne,sublevel_eq hf.continuous hab hb hp hfin (right_mem_Icc.mpr hab),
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

theorem absolute_poisson {H : Point (n+2) → ℝ} (hf : ContDiff ℝ ∞ H)
    (hne : ∀ᵐ x ∂volume, partial₀ H x ≠ 0) (hs : AllFrames H) (hab : a ≤ b)
    (hb : IsCompact (H ⁻¹' Icc a b)) (hp : 0 < volume.real (H ⁻¹' Icc a b))
    (hfin : volume (H ⁻¹' Iio a) ≠ ⊤)
    (u : ℝ → Point (n+2)) {Y : ℝ → Spectrum} (hy : QuantumReadout H u a b Y) :
    Tendsto (fun h => absoluteLaw H (sublevel_lt hf hne hab hb hp hfin)
      (Y h) (h^(n+2))) (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw) := by
  apply (quantum_poisson hf hne hs hab hb hp (volume.real (H ⁻¹' Iio a)) u hy).congr'
  filter_upwards [hy] with h hh
  exact (absoluteLaw_eq hf hne hab hb hp hfin _ hh.1 _).symm

end BerryTabor.Batch
