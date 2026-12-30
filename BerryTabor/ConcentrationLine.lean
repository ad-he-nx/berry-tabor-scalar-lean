module

public import BerryTabor.ConcentrationCountable

@[expose] public section


/-!
# Prevalence along lines and almost everywhere nondegeneracy

The countable intersection theorem allows distinct directions to be used
for each partial derivative and the Hessian determinant. The resulting
regularity event is Borel on the full space of smooth functions.
-/

noncomputable section

namespace BerryTabor.Cube

open Probe Probe.Jets Filter MeasureTheory Set Topology
open Rare.Box (Point)

variable {d : ℕ}

def line (v : Variation (Point d)) (t : ℝ) : Variation (Point d) :=
  ⟨t • v.val,v.smooth.const_smul t⟩

theorem line_continuous (v : Variation (Point d)) : Continuous (line v) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Joint (fun _ : ℝ => v.val) :=
    fun m => (v.smooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd
  exact hc.smul (fun _ => v.smooth) continuous_id k

theorem prevalent_line {P : Variation (Point d) → Prop}
    (hm : MeasurableSet {H | P H}) (v : Variation (Point d))
    (h : ∀ H, ∀ᵐ t : ℝ, P (translate H (line v t))) : Prevalent translate P := by
  refine ⟨_,hm,fun _ hh => hh,?_⟩
  intro U hU
  have hv : line v 0 = 0 := variation_eq (zero_smul _ _)
  have he : line v ⁻¹' U ∈ 𝓝 0 :=
    (line_continuous v).continuousAt.preimage_mem_nhds (hv.symm ▸ hU)
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp he
  let μ : ProbabilityMeasure ℝ := ⟨uniformBand 0 (δ/2),(Band.physical (half_pos hδ)).prob⟩
  have hc : IsCompact (line v '' Icc 0 (δ/2)) := isCompact_Icc.image (line_continuous v)
  refine ⟨μ.map (line v),line v '' Icc 0 (δ/2),hc,?_,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact hi (show t ∈ Metric.ball (0:ℝ) δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt (half_lt_self hδ))
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff (line_continuous v).measurable.aemeasurable
      (show MeasurableSet {w | w ∈ line v '' Icc 0 (δ/2)} from hc.measurableSet)]
    apply Measure.ae_smul_measure
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ ht => mem_image_of_mem _ ht
  intro H
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff (line_continuous v).measurable.aemeasurable
    (show MeasurableSet {w | translate H w ∈ {H | P H}} from
      (translate_continuous H).measurable hm)]
  exact Measure.ae_smul_measure (ae_restrict_of_ae (h H)) _

theorem prevalent_finite_exceptions {P : Variation (Point d) → Point d → Prop}
    (hm : MeasurableSet {z : Variation (Point d) × Point d | P z.1 z.2})
    (v : Variation (Point d))
    (hf : ∀ H x, {t : ℝ | ¬P (translate H (line v t)) x}.Finite) :
    Prevalent translate (fun H => ∀ᵐ x ∂volume, P H x) := by
  refine prevalent_line ?_ v ?_
  · simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := volume) hm.compl) measurable_const
  intro H
  have hc : Continuous (fun z : ℝ × Point d => (translate H (line v z.1),z.2)) :=
    ((translate_continuous H).comp ((line_continuous v).comp continuous_fst)).prodMk continuous_snd
  apply (Measure.ae_ae_comm (p := fun t x => P (translate H (line v t)) x)
    (hm.preimage hc.measurable)).mpr
  exact ae_of_all _ fun x => ae_iff.mpr ((hf H x).measure_zero _)

theorem prevalent_part (i : Fin d) :
    Prevalent translate (fun H : Variation (Point d) => ∀ᵐ x ∂volume, part i H.val x ≠ 0) := by
  let v : Variation (Point d) := ⟨fun x => x i, contDiff_apply ℝ (fun _ => ℝ) i⟩
  refine prevalent_finite_exceptions (P := fun H x => part i H.val x ≠ 0) ?_ v ?_
  · have hm := measurable_part (f := fun H : Variation (Point d) => H.val)
      i (fun H => H.smooth) (variation_joint d).continuous.measurable
    exact (measurableSet_eq_fun hm measurable_const).compl
  intro H x
  refine (finite_singleton (-part i H.val x)).subset ?_
  intro t ht
  have he : part i (fun y => H.val y + t * y i) x = 0 := not_ne_iff.mp ht
  simp only [part_add i H.smooth (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) i)),
    part_mul i t (contDiff_apply ℝ (fun _ => ℝ) i),part_proj,ite_true,mul_one] at he
  exact show t = _ by linarith

theorem prevalent_hessian (d : ℕ) :
    Prevalent translate (fun H : Variation (Point d) => ∀ᵐ x ∂volume,
      (hessian H.val x).det ≠ 0) := by
  let v : Variation (Point d) := ⟨radial,radial_smooth⟩
  refine prevalent_finite_exceptions (P := fun H x => (hessian H.val x).det ≠ 0) ?_ v ?_
  · have hm := measurable_det (f := fun H : Variation (Point d) => H.val)
      (fun H => H.smooth) (variation_joint d).continuous.measurable
    exact (measurableSet_eq_fun hm measurable_const).compl
  intro H x
  refine (finite_singular_shifts (hessian H.val x)).subset ?_
  intro t ht
  have he : (hessian (fun y => H.val y + t * radial y) x).det = 0 := not_ne_iff.mp ht
  rw [hessian_shift H.smooth t x] at he
  exact he

theorem prevalent_and {P Q : Variation (Point d) → Prop}
    (hp : Prevalent translate P) (hq : Prevalent translate Q) :
    Prevalent translate (fun H => P H ∧ Q H) := by
  let R (i : Bool) := if i then P else Q
  have hr : ∀ i, Prevalent translate (R i) := by
    rintro (_|_)
    · exact hq
    · exact hp
  obtain ⟨A,hA,h,hh⟩ := prevalent_all hr
  exact ⟨A,hA,fun H hH => ⟨h H hH true,h H hH false⟩,hh⟩

theorem prevalent_regular (d : ℕ) :
    Prevalent translate (fun H : Variation (Point d) => ∀ᵐ x ∂volume, Regular H.val x) := by
  obtain ⟨A,hA,h,hh⟩ := prevalent_and (prevalent_all prevalent_part) (prevalent_hessian d)
  exact ⟨A,hA,fun H hH => (ae_all_iff.mpr (h H hH).1).and (h H hH).2,hh⟩

end BerryTabor.Cube

