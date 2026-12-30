module

public import BerryTabor.MatchingBatch

@[expose] public section


/-!
# Changing the action length unit

A cube of side L uses mesh h/L in unit coordinates. A rational-interval
law on that grid, written with the physical scale h^d, therefore uses
the profile multiplied by L^d.
-/

noncomputable section

namespace BerryTabor

open Filter MeasureTheory Set Topology

variable {d m : ℕ} {L : ℝ}

def Profile.rescale (r : Profile) (w : ℝ) (hw : 0 ≤ w) : Profile where
  r x := w * r.r x
  measurable := r.measurable.const_mul _
  nonneg x := mul_nonneg hw (r.nonneg x)
  bounded := by
    obtain ⟨K,hK⟩ := r.bounded
    exact ⟨w*K,fun x => mul_le_mul_of_nonneg_left (hK x) hw⟩

theorem Profile.rescale_laplace (r : Profile) (p : Test) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    (r.rescale w hw.le).laplace p x = r.laplace (p.scale w⁻¹ (by positivity)) x := by
  simp only [Profile.laplace,Profile.target,Profile.rescale,Test.scale_mass,inv_inv]
  ring_nf

theorem physicalTest_scale (p : Test) (X : Spectrum) (h : ℝ) (hL : 0 < L)
    (d : ℕ) (x : ℝ) :
    physicalTest (p.scale (L^d)⁻¹ (by positivity)) X ((h/L)^d) x =
      physicalTest p X (h^d) x := by
  unfold physicalTest unfoldedTest
  refine Finset.prod_congr rfl fun i _ => ?_
  change p.factor ((L^d)⁻¹ * ((X.level i - x) / (h/L)^d)) = _
  rw [div_pow, div_div_eq_mul_div, ← mul_div_assoc, mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hL.ne'),mul_one]
  rfl

theorem div_tendsto_zero (hL : 0 < L) :
    Tendsto (fun h => h / L) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have hh : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh.div_const L,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact div_pos hh hL

theorem RationalLaw.rescale {X : ℝ → Spectrum} {r : Profile} (hl : RationalLaw d X r)
    (hL : 0 < L) :
    RationalLaw d (fun h => X (h/L)) (r.rescale (L^d) (pow_nonneg hL.le d)) := by
  intro a b hab p
  have ht := (hl a b hab (p.scale (L^d)⁻¹ (by positivity))).comp (div_tendsto_zero hL)
  unfold IntervalLaw
  simp_rw [Profile.rescale_laplace _ _ (pow_pos hL d)]
  simpa only [Function.comp_def,physicalTest_scale p _ _ hL] using ht

namespace Batch

open Rare.Box (Point)

def physical (L : ℝ) (H : Fin m → Point d → ℝ) (s : ℝ → Shift (m*d)) (h : ℝ) :=
  grid H (h/L) (s h)

theorem physical_rational {H : Fin m → Point d → ℝ} {r : Profile}
    (hl : ∀ s : ℝ → Shift (m*d), RationalLaw d (fun h => grid H h (s h)) r)
    (hL : 0 < L) (s : ℝ → Shift (m*d)) :
    RationalLaw d (physical L H s) (r.rescale (L^d) (pow_nonneg hL.le d)) := by
  have he := (hl (fun t => s (t*L))).rescale hL
  unfold physical
  simpa only [div_mul_cancel₀ _ hL.ne'] using he

theorem physical_weyl (H : Fin m → Point d → ℝ) (hL : 0 < L)
    (s : ℝ → Shift (m*d)) : Weyl d (physical L H s) ((m : ℝ) * L^d) := by
  have he := ((weyl H (fun t => s (t*L))).comp (div_tendsto_zero hL)).mul_const (L^d)
  apply he.congr'
  apply Eventually.of_forall
  intro h
  simp only [Function.comp_apply,div_mul_cancel₀ _ hL.ne',physical,div_pow]
  rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero _ hL.ne')]

end Batch
end BerryTabor
