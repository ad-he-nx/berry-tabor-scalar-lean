module

public import BerryTabor.Core
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-! # The Weyl-coordinate origin for absolutely continuous band volume -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Only increments of the cumulative volume on the physical band matter. -/
structure Cumulative (F ρ : ℝ → ℝ) (a b : ℝ) : Prop where
  mono : Monotone F
  positive : F a < F b
  nonneg : ∀ x, 0 ≤ ρ x
  measurable : Measurable ρ
  integrable : IntegrableOn ρ (Icc a b)
  increment : ∀ x ∈ Icc a b, (∫ e in Icc a x, ρ e) = F x - F a

namespace Cumulative
variable {F ρ : ℝ → ℝ} {a b : ℝ} (C : Cumulative F ρ a b)
include C

lemma lt : a < b := C.mono.reflect_lt C.positive

lemma continuous : ContinuousOn F (Icc a b) := by
  apply ((intervalIntegral.continuousOn_primitive C.integrable).add
    (continuousOn_const (c := F a))).congr
  intro x hx
  simp only [Pi.add_apply, ← integral_Icc_eq_integral_Ioc, C.increment x hx, sub_add_cancel]

omit C in
def weighted (ρ : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (ρ x))

lemma weight {s : Set ℝ} (hs : MeasurableSet s) :
    weighted ρ a b s = ENNReal.ofReal (∫ x in s ∩ Icc a b, ρ x) := by
  rw [weighted, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ofReal_integral_eq_lintegral_ofReal (C.integrable.mono_set inter_subset_right)
      (.of_forall C.nonneg)]

lemma total : weighted ρ a b univ = ENNReal.ofReal (F b - F a) := by
  rw [C.weight MeasurableSet.univ, univ_inter, C.increment _ (right_mem_Icc.mpr C.lt.le)]


lemma quantile (y : ℝ) (hy : F a ≤ y) :
    ∃ x ∈ Icc a b, F x = min (F b) y ∧ F ⁻¹' Iic y ∩ Icc a b = Icc a x := by
  let G := Icc a b ∩ F ⁻¹' Iic y
  have hc : IsCompact G := isCompact_Icc.of_isClosed_subset
    (C.continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨x,hx,hg⟩ := hc.exists_isGreatest ⟨a,left_mem_Icc.mpr C.lt.le,hy⟩
  have h0 : min (F b) y ∈ Icc (F a) (F b) := ⟨le_min C.positive.le hy,min_le_left _ _⟩
  obtain ⟨z,hz,hF⟩ := intermediate_value_Icc C.lt.le C.continuous h0
  refine ⟨x,hx.1,le_antisymm (le_min (C.mono hx.1.2) hx.2) ?_,?_⟩
  · rw [← hF]
    exact C.mono (hg (show z ∈ G from ⟨hz,hF.trans_le (min_le_right _ _)⟩))
  ext t
  exact ⟨fun h => ⟨h.2.1,hg ⟨h.2,h.1⟩⟩,fun h => ⟨(C.mono h.2).trans hx.2,
    h.1,h.2.trans hx.1.2⟩⟩

theorem push : Measure.map F (weighted ρ a b) = volume.restrict (Icc (F a) (F b)) := by
  have : IsFiniteMeasure (weighted ρ a b) := ⟨by rw [C.total]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_Iic
  intro y
  have he : Iic y ∩ Icc (F a) (F b) = Icc (F a) (min (F b) y) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [Measure.map_apply C.mono.measurable measurableSet_Iic,
    C.weight (C.mono.measurable measurableSet_Iic), Measure.restrict_apply measurableSet_Iic,
    he, Real.volume_Icc]
  by_cases hy : F a ≤ y
  · obtain ⟨x,hx,hf,hg⟩ := C.quantile y hy
    rw [hg, C.increment _ hx, hf]
  have hz : F ⁻¹' Iic y ∩ Icc a b = ∅ :=
    eq_empty_of_forall_notMem fun _ h => hy ((C.mono h.2.1).trans h.1)
  rw [hz, setIntegral_empty, ENNReal.ofReal_zero,
    ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((min_le_right _ _).trans (lt_of_not_ge hy).le))]


lemma regular : ∀ᵐ e ∂weighted ρ a b, 0 < ρ e ∧ HasDerivAt F (ρ e) e := by
  apply (ae_withDensity_iff C.measurable.ennreal_ofReal).mpr
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le C.lt.le).mpr C.integrable
  have hh := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le C.lt.le] at hh
  filter_upwards [hh] with e he
  intro hx hp
  refine ⟨ENNReal.ofReal_pos.mp (pos_of_ne_zero hp), ?_⟩
  have h := (he (Ioo_subset_Icc_self hx) a (left_mem_Icc.mpr C.lt.le)).add_const (F a)
  apply h.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with x hax
  simp only [intervalIntegral.integral_of_le hax.1, ← integral_Icc_eq_integral_Ioc,
    C.increment _ hax, sub_add_cancel]

def band (C : Cumulative F ρ a b) : Band where
  lo := F a
  hi := F b
  lt := C.positive
  F := F
  mono := C.mono
  ρ := ρ
  measurable := C.measurable
  μ := ENNReal.ofReal (F b - F a)⁻¹ • weighted ρ a b
  prob := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, C.total,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr C.positive)]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr C.positive)).ne'
      ENNReal.ofReal_ne_top
  uniform := by rw [Measure.map_smul _ C.mono.measurable.aemeasurable, C.push]; rfl
  regular := Measure.ae_smul_measure C.regular _

end Cumulative
end BerryTabor
