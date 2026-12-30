module

public import BerryTabor.MatchingLocalFourierClassicalOrder

@[expose] public section


/-!
# Adjoint reindexing at the level of weak symbol estimates

Testing on smooth chart vectors produces a right symbol. Its shifted
angular coefficients retain the same principal part and the one-order
gain. No full symbolic expansion of the adjoint is needed.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

local instance instRightSymbolCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instRightSymbolProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

open scoped ComplexConjugate

theorem freq_neg (k : Label d) : freq (-k) = freq k := by
  have he : (Angular.frequencies d).symm (-k) = - (Angular.frequencies d).symm k := by
    apply (Angular.frequencies d).injective
    rw [Equiv.apply_symm_apply]
    change _ = label _
    rw [label_neg]
    exact congrArg Neg.neg ((Angular.frequencies d).apply_symm_apply k).symm
  rw [freq,freq,he,norm_neg]

theorem lattice_add (h : ℝ) (n k : Label d) :
    latticePoint h (n+k) = latticePoint h n + latticePoint h k := by
  funext i
  simp only [latticePoint,Rare.Box.site,Pi.add_apply,Pi.zero_apply,Int.cast_add]
  ring

theorem Temperate.lattice_growth {p : Point d → ℝ} (hp : Temperate p) :
    ∃ (L : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k n,
      p (latticePoint h (n+k)) ≤ D * freq k ^ L * p (latticePoint h n) := by
  obtain ⟨B,N,hB,hN⟩ := hp.growth
  let L := coordBound d
  have hL : 0 ≤ L := norm_nonneg _
  refine ⟨N,B * (1+L)^N,by positivity,?_⟩
  intro h hh hh' k n
  have hf := zero_le_one.trans (freq_ge k)
  have he : 1 + ‖latticePoint h (n+k) - latticePoint h n‖ ≤ (1+L) * freq k := by
    have hu : h * L ≤ L := mul_le_of_le_one_left hL hh'
    have hz : ‖latticePoint h (n+k) - latticePoint h n‖ ≤ h*L*freq k := latticeStep h hh k n
    linarith [mul_le_mul_of_nonneg_right hu hf,freq_ge k]
  refine (hN (latticePoint h n) _).trans (mul_le_mul_of_nonneg_right ?_ (hp.pos _).le)
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) hB

def transposeMode (a : ℝ → Label d → Point d → ℂ) (h : ℝ) (k : Label d) (ξ : Point d) :=
  conj (a h (-k) (ξ + latticePoint h k))

namespace Classical
variable (A : Classical d)

theorem real_mode (k : Label d) (ξ : Point d) :
    conj (A.principal.mode (-k) ξ) = A.principal.mode k ξ := by
  change conj (mFourierCoeff (asAngular A.val ξ) (-k)) = mFourierCoeff (asAngular A.val ξ) k
  simp only [mFourierCoeff,neg_neg,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [mFourier_neg,asAngular]

theorem order_transpose (ha : A.Regular) {a : ℝ → Label d → Point d → ℂ} {m : ℕ}
    (ho : Order A.principal a m) : Order A.principal (transposeMode a) m := by
  obtain ⟨L,R,hR,hr⟩ := A.temperate.reduced.lattice_growth
  obtain ⟨T,ht⟩ := A.difference_all
  refine ⟨ho.growth,?_⟩
  intro j
  obtain ⟨N,D,hD,hs,hh⟩ := ho.bounds j
  obtain ⟨_,E,hE,hu,hv⟩ := ho.bounds (L+j)
  let r := decayOrder d + (T+j)
  obtain ⟨C,hC,hc⟩ := ht r (ha r).1
  let b (k : Label d) := majorant r C k * freq k ^ T
  let c (k : Label d) := R * (E (-k) * freq k ^ L)
  have hb (k) : 0 ≤ b k :=
    mul_nonneg (majorant_nonneg r hC k) (pow_nonneg (zero_le_one.trans (freq_ge k)) _)
  have hd (k) : 0 ≤ c k := mul_nonneg hR
    (mul_nonneg (hE _) (pow_nonneg (zero_le_one.trans (freq_ge k)) _))
  have hs' : Summable (fun k : Label d => b k * freq k ^ j) := by
    simpa only [b,r,mul_assoc,pow_add (freq _) T j] using majorant_summable (d := d) C (T+j)
  have hu' : Summable (fun k : Label d => c k * freq k ^ j) := by
    have he := (Equiv.neg (Label d)).summable_iff.mpr hu
    simpa only [c,Function.comp_def,Equiv.neg_apply,freq_neg,pow_add,mul_assoc] using he.mul_left R
  let B (k) := D k + (b k + c k)
  refine ⟨N,B,fun k => add_nonneg (hD _) (add_nonneg (hb _) (hd _)),?_,?_⟩
  · simpa only [B,add_mul] using hs.add (hs'.add hu')
  filter_upwards [hh,hv,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he hu (hp : 0 < h) (hp' : h < 1)
  intro k l n
  let x := latticePoint h n
  let y := latticePoint h (n+k)
  have hw := (A.temperate.reduced.pos x).le
  have hDB : D k ≤ B k := le_add_of_nonneg_right (add_nonneg (hb _) (hd _))
  obtain ⟨h₁,h₂,_⟩ := he k l n
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hDB (A.temperate.pos _).le),
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDB hp.le) (pow_nonneg (zero_le_one.trans (freq_ge l)) _)) hw),?_⟩
  have hx : ‖A.principal.mode k x - A.principal.mode k y‖ ≤
      h*b k*level A.weight 1 x :=
    (norm_sub_rev _ _).trans_le ((hc h hp hp'.le k k n).trans_eq (by unfold b x; ring))
  have hy : ‖A.principal.mode k y - transposeMode a h k x‖ ≤
      h*c k*level A.weight 1 x := by
    have heq : transposeMode a h k x = conj (a h (-k) y) := by
      unfold transposeMode x y; rw [lattice_add]
    rw [heq,← A.real_mode k y,← map_sub,Complex.norm_conj]
    refine (hu (-k) 0 (n+k)).2.2.trans ((mul_le_mul_of_nonneg_left
      (hr h hp hp'.le k n) (mul_nonneg hp.le (hE _))).trans_eq ?_)
    unfold c x
    ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A.principal.mode k y) _).trans
    ((add_le_add hx hy).trans (by
      change _ ≤ h * B k * level A.weight 1 x
      unfold B
      linarith only [mul_nonneg (mul_nonneg hp.le (hD k)) hw]))

end Classical
end BerryTabor.Toroidal.FourierLocal
