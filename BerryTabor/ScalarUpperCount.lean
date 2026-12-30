module

public import BerryTabor.ScalarLaw

@[expose] public section


/-! # The Weyl upper bound with arbitrary spectral labels and the unshifted volume difference -/
noncomputable section
namespace BerryTabor

open MeasureTheory Topology Set Filter Toroidal
open scoped ENNReal Classical
variable {X Y : Type} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ} {a b : ℝ}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {P : ℝ → Y →ₗ.[ℂ] Y} {d : ℕ} {Z : ℝ → Spectrum}

theorem Spectrum.size_congr {A B : Spectrum} (hm : ∀ t, A.multiplicity t = B.multiplicity t) :
    A.size = B.size := by
  let e (r : ℝ) : {i // A.level i = r} ≃ {i // B.level i = r} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact hm r)
  exact congrArg Nat.cast (Fintype.card_congr (Equiv.ofFiberEquiv e))

theorem PhaseWindow.volume_difference (V : PhaseWindow μ H a b) (ha : μ (H ⁻¹' {a}) = 0) :
    phaseSublevel μ H b - phaseSublevel μ H a = V.band.mass := by
  have he : H ⁻¹' Iic a = (H ⁻¹' Iio a) ∪ H ⁻¹' {a} := by
    ext x
    simp only [mem_preimage,mem_Iic,mem_union,mem_singleton_iff,mem_Iio]
    exact le_iff_lt_or_eq
  have hn : phaseSublevel μ H a = V.band.offset := by
    have hd : Disjoint (H ⁻¹' Iio a) (H ⁻¹' {a}) :=
      disjoint_left.mpr fun _ hy hz => (ne_of_lt hy) hz
    rw [phaseSublevel,measureReal_def,he,
      measure_union hd (V.measurable (measurableSet_singleton a)),ha,add_zero]
    rfl
  rw [V.sublevel_top,hn,add_sub_cancel_left]

omit [CompleteSpace Y] in
theorem PhaseWindow.unfolded_mem (V : PhaseWindow μ H a b)
    (hz : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Z h)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, phaseSublevel μ H ((Z h).level i) ∈
      Icc (phaseSublevel μ H a) (phaseSublevel μ H b) := by
  filter_upwards [hz] with h hh
  intro i
  have ht : μ (H ⁻¹' Iic b) ≠ ∞ := by
    have hu : H ⁻¹' Iic b ⊆ (H ⁻¹' Iio a) ∪ H ⁻¹' Icc a b :=
      fun x hx => (lt_or_ge (H x) a).imp_right fun hy => ⟨hy,hx⟩
    exact measure_ne_top_of_subset hu (measure_union_ne_top V.below V.finite)
  have hf := measure_ne_top_of_subset (preimage_mono (Iic_subset_Iic.mpr (hh.1 i).2)) ht
  exact ⟨measureReal_mono (preimage_mono (Iic_subset_Iic.mpr (hh.1 i).1)) hf,
    measureReal_mono (preimage_mono (Iic_subset_Iic.mpr (hh.1 i).2)) ht⟩

theorem Toroidal.LocalFourier.unfolded_upper (hp : LocalFourier μ H P d)
    (V : PhaseWindow μ H a b) (ha : μ (H ⁻¹' {a}) = 0)
    (hf : ∃ t : ℝ, 0 < t ∧ μ (H ⁻¹' Icc (a-t) (b+t)) ≠ ⊤)
    (hz : ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Z h)) :
    ∀ c > phaseSublevel μ H b - phaseSublevel μ H a,
      ∀ᶠ h : ℝ in 𝓝[>] 0, h^d * (Z h).size < c := by
  rw [V.volume_difference ha]
  intro c hc
  filter_upwards [hp.upper V hf c hc,hp.discrete.multiplicity hz] with h hh hm
  rwa [← Spectrum.size_congr hm]

end BerryTabor
