module

public import BerryTabor.Origin
public import BerryTabor.Density
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

@[expose] public section


/-! # The Weyl function and its density from exhaustion in phase volume -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

theorem Cumulative.physical {F ρ : ℝ → ℝ} {a b : ℝ} (C : Cumulative F ρ a b) :
    Physical C.band a b := ⟨C.nonneg, rfl, C.integrable⟩

/-- The projected Liouville volume restricted to the energy interval.
The constant below is the phase volume *strictly* below the interval. -/
structure PhaseBand where
  a : ℝ
  b : ℝ
  ab : a ≤ b
  offset : ℝ
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  positive : 0 < ν.real univ
  support : ∀ᵐ e ∂ν, e ∈ Icc a b

attribute [instance] PhaseBand.finite

namespace PhaseBand
variable (V : PhaseBand)

def mass := V.ν.real univ
def F (x : ℝ) := V.offset + V.ν.real (Iic x)
def ρ (x : ℝ) := (V.ν.rnDeriv volume x).toReal

def Subvolume (r : Profile) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s → (∫ x in s ∩ Icc V.a V.b, r.r x) ≤ V.ν.real s

lemma cdf (x : ℝ) : V.F x = V.offset + V.ν.real (Iic x ∩ Icc V.a V.b) := by
  rw [← measureReal_restrict_apply measurableSet_Iic, Measure.restrict_eq_self_of_ae_mem V.support]
  rfl

lemma bottom (h : V.ν ≪ volume) : V.F V.a = V.offset := by
  have he : Iic V.a ∩ Icc V.a V.b = {V.a} := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff]
    constructor
    · exact fun hz => le_antisymm hz.1 hz.2.1
    rintro rfl
    exact ⟨le_rfl, le_rfl, V.ab⟩
  rw [V.cdf, he, measureReal_def, h (measure_singleton _), ENNReal.toReal_zero, add_zero]

lemma top : V.F V.b = V.offset + V.mass := by
  have he : ∀ᵐ e ∂V.ν, e ∈ Iic V.b := V.support.mono fun _ h => h.2
  rw [F, mass, measureReal_def, measureReal_def, ← Measure.restrict_apply_univ (μ := V.ν) (s := Iic V.b),
    Measure.restrict_eq_self_of_ae_mem he]


theorem cumulative (h : V.ν ≪ volume) : Cumulative V.F V.ρ V.a V.b where
  mono _ _ hxy := add_le_add le_rfl (measureReal_mono (Iic_subset_Iic.mpr hxy))
  positive := by rw [V.bottom h, V.top]; exact lt_add_of_pos_right _ V.positive
  nonneg _ := ENNReal.toReal_nonneg
  measurable := (V.ν.measurable_rnDeriv volume).ennreal_toReal
  integrable := Measure.integrable_toReal_rnDeriv.integrableOn
  increment x hx := by
    have he : Iic x ∩ Icc V.a V.b = Icc V.a x := by
      ext y
      exact ⟨fun hy => ⟨hy.2.1,hy.1⟩,fun hy => ⟨hy.2,hy.1,hy.2.trans hx.2⟩⟩
    rw [V.cdf, V.bottom h, he, add_sub_cancel_left]
    exact Measure.setIntegral_toReal_rnDeriv h _

theorem ac (he : ∀ δ : ℝ, 0 < δ → ∃ r : Profile, V.Subvolume r ∧
    V.mass - r.volumeOn V.a V.b ≤ δ) : V.ν ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hn
  apply (measureReal_eq_zero_iff (measure_ne_top V.ν s)).mp
  by_contra h
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  obtain ⟨r, hr, hδ⟩ := he _ (half_pos hp)
  have heq : sᶜ ∩ Icc V.a V.b =ᵐ[volume] Icc V.a V.b := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ s by simpa [ae_iff] using hn] with x hx
    simp [hx]
  have hh := hr _ hs.compl
  rw [setIntegral_congr_set heq, measureReal_compl hs] at hh
  unfold mass Profile.volumeOn at hδ
  linarith

theorem dominates (h : V.ν ≪ volume) {r : Profile} (hr : V.Subvolume r) :
    ∀ᵐ e ∂volume.restrict (Icc V.a V.b), r.r e ≤ V.ρ e := by
  apply ae_le_of_forall_setIntegral_le (r.density_integrable _)
    (V.cumulative h).integrable
  intro s hs _
  rw [Measure.restrict_restrict hs]
  apply (hr s hs).trans
  apply le_of_eq
  refine Eq.trans ?_ (Measure.setIntegral_toReal_rnDeriv h _).symm
  exact measureReal_congr (V.support.mono fun e he => by simp [he])

end PhaseBand
end BerryTabor
