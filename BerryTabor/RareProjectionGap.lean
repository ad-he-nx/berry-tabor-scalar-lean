module

public import BerryTabor.RareProjectedMeasure
public import BerryTabor.RareSmallBlocks

@[expose] public section


/-!
# Removing the discarded part of the continuous domain

The projected measure of the retained domain is dominated by that of the
full domain. The loss of action volume bounds their integrated density
difference, without a pointwise smallness assumption on the missing part.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

lemma projected_real {f : ℝ → ℝ} (hn : ∀ e, 0 ≤ f e)
    {s : Set ℝ} (hs : MeasurableSet s) (hi : IntegrableOn f s) :
    (projected f).real s = ∫ e in s, f e := by
  rw [Measure.real_def, projected, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

lemma projected_add {f g : ℝ → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) (hm : Measurable g) :
    projected (fun e => f e + g e) = projected f + projected g := by
  unfold projected
  simp_rw [ENNReal.ofReal_add (hf _) (hg _)]
  exact withDensity_add_right _ hm.ennreal_ofReal

lemma projected_sum {Q : Type*} [Fintype Q] (f : Q → ℝ → ℝ)
    (hf : ∀ q e, 0 ≤ f q e) (hm : ∀ q, Measurable (f q)) :
    projected (fun e => ∑ q, f q e) = ∑ q, projected (f q) := by
  classical
  generalize (Finset.univ : Finset Q) = s
  induction s using Finset.induction_on with
  | empty => simp [projected]
  | @insert q s hq ih =>
    simp_rw [Finset.sum_insert hq, add_comm (f q _)]
    rw [projected_add (fun e => Finset.sum_nonneg fun i _ => hf i e) (hf q) (hm q), ih,
      add_comm]

lemma discarded_bound {a b d : ℝ} (hab : a < b) {ρ τ : ℝ → ℝ}
    (hc : Continuous ρ) (hn : ∀ e, 0 ≤ ρ e) (ht : ∀ e, 0 ≤ τ e)
    (hi : IntegrableOn τ (Icc a b)) (h : projected ρ ≤ projected τ)
    (hd : (projected τ).real (Icc a b) ≤ (projected ρ).real (Icc a b) + d) :
    (∫ e, |ρ e - τ e| ∂(Band.physical hab).μ) ≤ (b-a)⁻¹ * d := by
  have ha := sub_pos.mpr hab
  have hc' : IntegrableOn ρ (Icc a b) := hc.integrableOn_Icc (a := a) (b := b)
  have he : (fun e => |ρ e - τ e|) =ᵐ[volume.restrict (Icc a b)] (fun e => τ e - ρ e) := by
    filter_upwards [ae_restrict_of_ae (ae_le_of_projected_le hc.measurable ht h)] with e hle
    exact (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hle))
  change (∫ e, |ρ e - τ e| ∂uniformBand a b) ≤ _
  rw [uniformBand, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le),
    smul_eq_mul, integral_congr_ae he, integral_sub hi hc',
    ← projected_real ht measurableSet_Icc hi, ← projected_real hn measurableSet_Icc hc']
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hd) (inv_nonneg.mpr ha.le)

namespace Slices

variable {Z : Type*} [MeasurableSpace Z] {a b : Z → ℝ} {m D δ η : ℝ}
    (B F : Slices a b m) (μ : Measure Z) [IsFiniteMeasure μ]

def cost (m D δ η W V : ℝ) : ℝ :=
  V * ((D * δ + η) / m^2 + 2 * W * δ / m)

/-- Comparing the retained projection with a reference projection. -/
theorem projection_gap {l r d V : ℝ} (hlr : l < r)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hD : 0 ≤ D) (hm : 0 < m)
    (hv : μ.real univ ≤ V)
    (hf : ∀ᵐ z ∂μ, ∀ x ∈ Icc (a z) (b z), |(B.branch z).f x - (F.branch z).f x| ≤ δ)
    (hj : ∀ᵐ z ∂μ, ∀ x ∈ Icc (a z) (b z), |(B.branch z).J x - (F.branch z).J x| ≤ η)
    (hr : ∀ᵐ z ∂μ, (B.branch z).Regular D)
    {ρ : ℝ → ℝ} (hc : Continuous ρ) (hn : ∀ e, 0 ≤ ρ e)
    (h : projected ρ ≤ projected (B.density μ))
    (hd : (projected (B.density μ)).real (Icc l r) ≤ (projected ρ).real (Icc l r) + d) :
    (∫ e, |ρ e - F.density μ e| ∂(Band.physical hlr).μ) ≤
      (r-l)⁻¹ * d + cost m D δ η (2 * (r-l)⁻¹) V := by
  let ν := (Band.physical hlr).μ
  have hI : IntegrableOn (B.density μ) (Icc l r) :=
    B.integrable_density μ (volume.restrict (Icc l r))
  have hi : Integrable ρ ν := hc.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable (fun e => |ρ e - B.density μ e|) ν := (hi.sub (B.integrable_density μ ν)).abs
  have h2 : Integrable (fun e => |B.density μ e - F.density μ e|) ν := ((B.integrable_density μ ν).sub (F.integrable_density μ ν)).abs
  have hb := discarded_bound hlr hc hn (B.nonneg μ) hI h hd
  have ht := B.projection_integral F μ (Band.interval_bound hlr) hδ hη hD hf hj hr
  have hp := sub_pos.mpr hlr
  calc
    _ ≤ ∫ e, |ρ e - B.density μ e| + |B.density μ e - F.density μ e| ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h1.add h2)
        (ae_of_all _ fun e => abs_sub_le _ _ _)
    _ ≤ _ := by
      rw [integral_add h1 h2]
      exact add_le_add hb (ht.trans (mul_le_mul_of_nonneg_right hv (by positivity)))

end Slices
end BerryTabor.Rare
