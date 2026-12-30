module

public import BerryTabor.Selection

@[expose] public section


/-! # Exact volume and projected density of the selected boxes -/
noncomputable section
namespace BerryTabor.Selection
open MeasureTheory Set Filter
open scoped ContDiff
open Rare.Box (Point core partial₀)
open Rare.Box.UnitGrid (profile)

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    (B : Selection V O f) (hf : ∀ j, ContDiff ℝ ∞ (f j))

include hf

theorem piece (s : Set ℝ) (hs : MeasurableSet s) (i : Fin B.m) :
    (B.L : ℝ)^(n+2) * (∫ y in s, (profile (B.action i)).r y) =
      volume.real (B.cell i ∩ f (B.κ i) ⁻¹' s) := by
  have hc := (hf (B.κ i)).continuous.measurable
  have he := Cube.project ((hf _).comp ((B.F i).chart_smooth B.L)) (B.increasing hf i)
  have hi : (∫ y in s, (profile (B.action i)).r y) =
      ((volume.restrict (core 0 1)).map (B.action i)).real s := by
    rw [action,he,measureReal_def,withDensity_apply _ hs,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (profile _).nonneg) (profile _).measurable.aestronglyMeasurable]
  rw [inter_comm,← measureReal_restrict_apply (hc hs),← map_measureReal_apply hc hs,
    cell,(B.F i).projection B.length_pos hc,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (pow_nonneg B.length_pos.le _),hi]
  rfl

theorem projected (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ y in s ∩ Icc V.a V.b, B.density.r y) =
      ∑ i, volume.real (B.cell i ∩ f (B.κ i) ⁻¹' s) := by
  let t := s ∩ Icc V.a V.b
  let : IsFiniteMeasure (volume.restrict t) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top⟩
  change (∫ y in t, (B.L : ℝ)^(n+2) * ∑ i, (profile (B.action i)).r y) = _
  rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
    (profile (B.action i)).density_integrable _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.piece hf t (hs.inter measurableSet_Icc)]
  congr 1
  ext x
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Ioo_subset_Icc_self (B.sub i h.1).2⟩⟩

theorem volumeOn : B.density.volumeOn V.a V.b = ∑ i, volume.real (B.cell i) := by
  simpa only [Profile.volumeOn,univ_inter,preimage_univ,inter_univ] using B.projected hf univ MeasurableSet.univ

end BerryTabor.Selection
