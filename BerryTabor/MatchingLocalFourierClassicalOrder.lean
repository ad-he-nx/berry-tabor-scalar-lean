module

public import BerryTabor.MatchingLocalFourierDerivatives
public import BerryTabor.MatchingLocalFourierOrder

@[expose] public section


/-!
# From mixed derivative estimates to the weak matrix assumptions

Here the h-dependent part has one momentum order less than the
principal part. No expansion beyond the first residual term is needed.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instClassicalOrderCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instClassicalOrderProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Classical

variable (A : Classical d)

theorem difference_all :
    ∃ (N : ℕ), ∀ r : ℕ, A.MixedAt r → ∃ (C : ℝ), 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ k l n, ‖A.principal.mode k (latticePoint h (n+l)) -
        A.principal.mode k (latticePoint h n)‖ ≤
        h * majorant r C k * freq l ^ N * level A.weight 1 (latticePoint h n) := by
  obtain ⟨N,hN⟩ := A.temperate.reduced.vector_shift_all
  refine ⟨N,?_⟩
  intro r h
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨C,hC,hc⟩ := hN (G := AngularPair d r) hD
  refine ⟨C,hC,?_⟩
  intro h hh hh' k l n
  let ξ := latticePoint h n
  let η := latticePoint h (n+l)
  let W := h * freq l ^ N * level A.weight 1 ξ
  have hp : 0 < W := mul_pos (mul_pos hh (pow_pos (zero_lt_one.trans_le (freq_ge l)) _))
    (A.temperate.reduced.pos ξ)
  let f := asAngular A.val
  let g := f η - f ξ
  have hu (t y) : ‖A.mixedAt r t y η - A.mixedAt r t y ξ‖ ≤ C * W :=
    (hc (A.mixedAt r t y) (he t y).1 (he t y).2 h hh hh' l n).trans_eq (by unfold W ξ; ring!)
  have hs : ∀ x, ContDiff ℝ ∞ (f x ∘ project) := A.angular.choose_spec.2.smooth
  have hb (t) : ‖g t‖ ≤ C*W := (norm_fst_le _).trans (hu t 0)
  have hd (y) : ‖iteratedFDeriv ℝ r (g ∘ project) y‖ ≤ C*W := by
    change ‖iteratedFDeriv ℝ r ((f η ∘ project) - (f ξ ∘ project)) y‖ ≤ _
    rw [iteratedFDeriv_sub ((hs η).of_le (by simp)) ((hs ξ).of_le (by simp)),Pi.sub_apply]
    exact (norm_snd_le _).trans (hu 0 y)
  have hsub : A.principal.mode k η - A.principal.mode k ξ = mFourierCoeff g k := by
    have hu : Continuous (f η) := A.angular.choose_spec.2.continuous η
    have hv : Continuous (f ξ) := A.angular.choose_spec.2.continuous ξ
    change mFourierCoeff (f η) k - mFourierCoeff (f ξ) k = mFourierCoeff (f η-f ξ) k
    unfold mFourierCoeff
    simp only [Pi.sub_apply,smul_eq_mul,mul_sub]
    rw [integral_sub]
    · exact ((mFourier (-k)).continuous.mul hu).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((mFourier (-k)).continuous.mul hv).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hsub]
  exact (majorant_estimate hC hp ((hs η).sub (hs ξ)) hb hd k).trans_eq
    (by unfold W ξ; ring!)

def Regular := ∀ r : ℕ, A.MixedAt r ∧
  ∃ D : ℝ, 0 ≤ D ∧ UniformAt A.weight r D (asAngular A.val)

def Lower (u : ℝ → Point d → Angle d → ℂ) :=
  ∀ r : ℕ, ∃ E : ℝ, 0 ≤ E ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, UniformAt (level A.weight 1) r E (u h)

def fullMode (u : ℝ → Point d → Angle d → ℂ) (h : ℝ) (k : Label d) (ξ : Point d) :=
  mFourierCoeff (A.total (u h) h ξ) k

variable {u : ℝ → Point d → Angle d → ℂ}

theorem lower_bound (hu : A.Lower u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, AngularBounds A.weight C (u h) := by
  obtain ⟨C,hC,hc⟩ := hu (decayOrder d)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with h hh
  have he (ξ) : C * level A.weight 1 ξ ≤ C * A.weight ξ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (A.temperate.pos _).le (decay_le _ _)) hC
  exact ⟨fun ξ => (hh ξ).1,fun ξ t => ((hh ξ).2.1 t).trans (he _),
    fun ξ y => ((hh ξ).2.2 y).trans (he _)⟩

theorem order (ha : A.Regular) (hu : A.Lower u) :
    ∃ m : ℕ, Order A.principal (A.fullMode u) m := by
  obtain ⟨m,M,hM,hm⟩ := A.temperate.growth_bound
  obtain ⟨_,_,hl⟩ := A.lower_bound hu
  refine ⟨m,⟨M,hM,hm⟩,?_⟩
  intro j
  let r := decayOrder d + j
  obtain ⟨hr,D,hD,hd⟩ := ha r
  obtain ⟨N,hN⟩ := A.difference_all
  obtain ⟨C,hC,hc⟩ := hN r hr
  obtain ⟨E,hE,he⟩ := hu r
  let b (k : Label d) := majorant r D k + majorant r C k + majorant r E k
  have h₁ (k : Label d) := majorant_nonneg r hD k
  have h₂ (k : Label d) := majorant_nonneg r hC k
  have h₃ (k : Label d) := majorant_nonneg r hE k
  refine ⟨N,b,fun k => add_nonneg (add_nonneg (h₁ k) (h₂ k)) (h₃ k),?_,?_⟩
  · simpa only [b,r,add_mul] using
      ((majorant_summable (d := d) D j).add (majorant_summable C j)).add
        (majorant_summable E j)
  filter_upwards [hl,he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hl' hh (hp : 0 < h) (hh' : h < 1)
  intro k l n
  let ξ := latticePoint h n
  have hq := A.temperate.pos ξ
  have hw := A.temperate.reduced.pos ξ
  obtain ⟨hs,hb,ht⟩ := hd ξ
  refine ⟨(majorant_estimate hD hq hs hb ht k).trans
    (mul_le_mul_of_nonneg_right (by unfold b; linarith [h₂ k,h₃ k]) hq.le),?_,?_⟩
  · exact (hc h hp hh'.le k l n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold b; linarith [h₁ k,h₃ k]) hp.le) (pow_nonneg (zero_le_one.trans (freq_ge l)) _)) hw.le)
  change ‖A.principal.mode k ξ - A.fullMode u h k ξ‖ ≤ h*b k * level A.weight 1 ξ
  rw [fullMode,A.mode_total hl',← sub_sub,sub_self,zero_sub,norm_neg,norm_mul,
    Complex.norm_of_nonneg hp.le,mul_assoc]
  obtain ⟨hs',hb',ht'⟩ := hh ξ
  exact mul_le_mul_of_nonneg_left ((majorant_estimate hE hw hs' hb' ht' k).trans
    (mul_le_mul_of_nonneg_right (by unfold b; linarith [h₁ k,h₂ k]) hw.le)) hp.le

end Classical
end BerryTabor.Toroidal.FourierLocal
