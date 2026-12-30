module

public import BerryTabor.ScaleLimit
public import BerryTabor.SpectralBand
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-!
# Physical and unfolded intensities

The Weyl mass missing from a chart union bounds the error in the
Laplace functional, even when the full density vanishes in a gap.
-/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter
open scoped Topology

def Band.mass (B : Band) : ℝ := B.hi - B.lo
lemma Band.mass_pos (B : Band) : 0 < B.mass := sub_pos.mpr B.lt

structure Physical (B : Band) (a b : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ B.ρ e
  density : B.μ = ENNReal.ofReal B.mass⁻¹ •
    (volume.restrict (Icc a b)).withDensity (fun e => ENNReal.ofReal (B.ρ e))
  integrable : IntegrableOn B.ρ (Icc a b)

variable {a b : ℝ} {B : Band} {d : ℕ} {X : ℝ → Spectrum} {r : Profile}

lemma Physical.integral (P : Physical B a b) (f : ℝ → ℝ) :
    (∫ e, f e ∂B.μ) = B.mass⁻¹ * ∫ e in Icc a b, B.ρ e * f e := by
  rw [P.density, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr B.mass_pos.le),
    smul_eq_mul, integral_withDensity_eq_integral_toReal_smul B.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (P.nonneg _)]

lemma Physical.total (P : Physical B a b) : (∫ e in Icc a b, B.ρ e) = B.mass := by
  have hh := P.integral (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hh
  have hm := B.mass_pos.ne'
  field_simp at hh
  exact hh.symm

lemma RationalLaw.setLaw (H : RationalLaw d X r) (a b : ℝ) :
    SetLaw d X r (volume.restrict (Icc a b)) := by
  obtain ⟨l,hl⟩ := exists_rat_lt a
  obtain ⟨u,hu⟩ := exists_rat_gt b
  intro p S hS
  have hsub : S ∩ Icc a b ⊆ Ioo (l:ℝ) u :=
    fun _ h => ⟨hl.trans_le h.2.1,h.2.2.trans_lt hu⟩
  have hh := H.restricted p l u (S ∩ Icc a b) (hS.inter measurableSet_Icc)
  simp only [Measure.restrict_restrict (hS.inter measurableSet_Icc), inter_eq_self_of_subset_left
    hsub] at hh
  simpa only [Measure.restrict_restrict hS] using hh

def mixture (B : Band) (a b : ℝ) (p : Test) (r : Profile) : ℝ :=
  B.mass⁻¹ * ∫ e in Icc a b, weightedLimit p r (B.ρ e) e

theorem Physical.model (P : Physical B a b) (H : RationalLaw d X r)
    (hb : BoundedMass d X) (p : Test) :
    Tendsto (fun h => modelAverage B p (X h) (h^d)) (𝓝[>] (0:ℝ)) (𝓝 (mixture B a b p r)) := by
  have ht := ((H.setLaw a b).weighted Measure.restrict_le_self p hb B.measurable
    P.nonneg P.integrable).const_mul B.mass⁻¹
  apply ht.congr'
  refine .of_forall fun h => ?_
  dsimp only
  rw [modelAverage, P.integral]
  simp only [weightedTest, linearTest, modelTest, div_mul_eq_mul_div, mul_comm (B.ρ _)]


lemma weightedLimit_error (p : Test) (e : ℝ) (c : ℝ) (h : r.r e ≤ c) :
    |weightedLimit p r c e - c*p.poisson| ≤ p.mass * (c - r.r e) := by
  have hc := (r.nonneg e).trans h
  have hm := p.mass_nonneg
  rcases hc.eq_or_lt with rfl | hc
  · simp only [weightedLimit, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg hm (sub_nonneg.mpr h)
  rw [weightedLimit, Test.poisson, ← mul_sub, abs_mul, abs_of_pos hc]
  apply (mul_le_mul_of_nonneg_left (Rare.exp_neg_distance
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) hm) (r.nonneg e)) hm) hc.le).trans
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, mul_sub, ← mul_assoc, mul_inv_cancel_left₀ hc.ne',
    abs_sub_comm, mul_comm c, ← mul_sub, abs_of_nonneg (mul_nonneg hm (sub_nonneg.mpr h))]

lemma Profile.density_integrable (r : Profile) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable r.r ν := by
  obtain ⟨K,hK⟩ := r.bounded
  exact (integrable_const K).mono' r.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (r.nonneg x)]; exact hK x)

def Profile.volumeOn (r : Profile) (a b : ℝ) : ℝ := ∫ e in Icc a b, r.r e

theorem Physical.mixture_error (P : Physical B a b) (p : Test)
    (hr : ∀ᵐ e ∂volume.restrict (Icc a b), r.r e ≤ B.ρ e) :
    |mixture B a b p r - p.poisson| ≤ B.mass⁻¹ * p.mass * (B.mass - r.volumeOn a b) := by
  let ν := volume.restrict (Icc a b)
  have hi : Integrable B.ρ ν := P.integrable
  have hh : Integrable (fun e => weightedLimit p r (B.ρ e) e) ν := hi.mono'
    (weightedLimit_measurable p r B.measurable).aestronglyMeasurable
    (.of_forall fun e => weightedLimit_bound p r _ _ (P.nonneg e))
  have hg := hi.mul_const p.poisson
  have he : p.poisson = B.mass⁻¹ * ∫ e, B.ρ e * p.poisson ∂ν := by
    rw [integral_mul_const, show (∫ e, B.ρ e ∂ν) = B.mass from P.total,
      inv_mul_cancel_left₀ B.mass_pos.ne']
  unfold mixture
  nth_rw 1 [he]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr B.mass_pos),
    ← integral_sub hh hg, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr B.mass_pos).le
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ e, p.mass * (B.ρ e - r.r e) ∂ν := integral_mono_ae
      (hh.sub hg).abs ((hi.sub (r.density_integrable ν)).const_mul _)
      (hr.mono fun e hh' => weightedLimit_error p e _ hh')
    _ = _ := by
      rw [integral_const_mul, integral_sub hi (r.density_integrable ν),
        show (∫ e, B.ρ e ∂ν) = B.mass from P.total]
      rfl

end BerryTabor
