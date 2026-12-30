module

public import BerryTabor.UnityBroadMixed
public import BerryTabor.SameOrderEstimate

@[expose] public section


/-! # Rapid uniform Fourier bounds for the full symbol -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

local instance instBroadCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instBroadProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open scoped ComplexConjugate

namespace BroadEstimates
variable (ha : BroadEstimates a f r)

include ha


omit ha in
theorem subtract {u v : Angle d → ℂ}
    (hu : ContDiff ℝ ∞ (u ∘ project)) (hv : ContDiff ℝ ∞ (v ∘ project)) (k : Label d) :
    mFourierCoeff u k - mFourierCoeff v k = mFourierCoeff (u-v) k := by
  have hc : Continuous u :=
    ((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
      hu.continuous
  have hd : Continuous v :=
    ((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
      hv.continuous
  unfold mFourierCoeff
  simp only [Pi.sub_apply,smul_eq_mul,mul_sub]
  rw [integral_sub]
  · exact ((mFourier (-k)).continuous.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((mFourier (-k)).continuous.mul hd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem oscillation : ∃ N : ℕ, ∀ j : ℕ, ∃ D : Label d → ℝ,
    (∀ k, 0 ≤ D k) ∧ Summable (fun k => D k * freq k ^ j) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k l n,
      let ξ := latticePoint h n
      ‖FourierTable a h k ξ‖ ≤ D k * symbolWeight r ξ ∧
      ‖FourierTable a h k (latticePoint h (n+l)) - FourierTable a h k ξ‖ ≤
        h * D k * freq l ^ N * level (symbolWeight r) 1 ξ := by
  have hw := symbolWeight_temperate d ha.positive.le
  obtain ⟨N,hN⟩ := hw.reduced.vector_shift_all
  refine ⟨N,?_⟩
  intro j
  let s := decayOrder d + j
  obtain ⟨D,hD,hd⟩ := ha.mixedAt s
  obtain ⟨C,hC,hc⟩ := hN (G := Classical.AngularPair d s) hD
  obtain ⟨E,hE,he⟩ := ha.uniform s
  let b (k : Label d) := majorant s C k + majorant s E k
  have h₁ (k : Label d) := majorant_nonneg s hC k
  have h₂ (k : Label d) := majorant_nonneg s hE k
  refine ⟨b,fun k => add_nonneg (h₁ _) (h₂ _),?_,?_⟩
  · simpa only [b,s,add_mul] using
      (majorant_summable (d := d) C j).add (majorant_summable E j)
  filter_upwards [hd,he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hm hu (hp : 0 < h) (hh : h < 1)
  intro k l n
  let ξ := latticePoint h n
  let η := latticePoint h (n+l)
  let W := h * freq l ^ N * level (symbolWeight r) 1 ξ
  have hq : 0 < W := mul_pos (mul_pos hp (pow_pos (zero_lt_one.trans_le (freq_ge l)) _))
    (hw.reduced.pos ξ)
  obtain ⟨hs,hb,ht⟩ := hu ξ
  refine ⟨(majorant_estimate hE (hw.pos ξ) hs hb ht k).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (h₁ _)) (hw.pos ξ).le),?_⟩
  let g := a h η - a h ξ
  have hdiff (t y) : ‖pair s (a h) t y η - pair s (a h) t y ξ‖ ≤ C * W :=
    (hc (pair s (a h) t y) (hm t y).1 (hm t y).2 h hp hh.le l n).trans_eq
      (by unfold W ξ; ring!)
  have hval (t) : ‖g t‖ ≤ C*W := (norm_fst_le _).trans (hdiff t 0)
  have hder (y) : ‖iteratedFDeriv ℝ s (g ∘ project) y‖ ≤ C*W := by
    change ‖iteratedFDeriv ℝ s ((a h η ∘ project) - (a h ξ ∘ project)) y‖ ≤ _
    rw [iteratedFDeriv_sub ((hu η).1.of_le (by simp)) (hs.of_le (by simp)),Pi.sub_apply]
    exact (norm_snd_le _).trans (hdiff 0 y)
  rw [FourierTable,FourierTable,subtract (hu η).1 hs k]
  exact ((majorant_estimate hC hq ((hu η).1.sub hs) hval hder k).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (h₂ _)) hq.le)).trans_eq
      (by unfold W ξ b; ring!)

end BroadEstimates
end BerryTabor.Toroidal.FourierLocal
