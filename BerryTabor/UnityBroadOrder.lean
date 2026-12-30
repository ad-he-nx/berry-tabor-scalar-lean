module

public import BerryTabor.UnityBroadResidual

@[expose] public section


/-!
# Weighted lattice estimates for the transposed full symbol

Transposition shifts the momentum by a lattice mode. The weight and its
first reduction cost fixed powers of that mode. Uniform angular regularity
of all orders pays for those powers.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}

local instance instBroadOrderCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instBroadOrderProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open scoped ComplexConjugate

namespace BroadEstimates
variable (ha : BroadEstimates a f r)

include ha


theorem order : ∃ m : ℕ,
    SameOrder ha.classical.principal (transposeMode (FourierTable a)) m := by
  have hw := symbolWeight_temperate d ha.positive.le
  obtain ⟨m,M,hM,hm⟩ := hw.growth_bound
  obtain ⟨L,U,hU,hu⟩ := hw.lattice_growth
  obtain ⟨T,V,hV,hv⟩ := hw.reduced.lattice_growth
  obtain ⟨N,hN⟩ := ha.oscillation
  refine ⟨m,⟨M,hM,hm⟩,?_,ha.rightResidual⟩
  intro j
  obtain ⟨D,hD,hs,hd⟩ := hN (L+j)
  obtain ⟨E,hE,ht,he⟩ := hN (T+j)
  let c (k : Label d) := D (-k) * (U * freq k ^ L)
  let b (k : Label d) := E (-k) * (V * freq k ^ T)
  have hc (k) : 0 ≤ c k := mul_nonneg (hD _) (mul_nonneg hU
    (pow_nonneg (zero_le_one.trans (freq_ge k)) _))
  have hb (k) : 0 ≤ b k := mul_nonneg (hE _) (mul_nonneg hV
    (pow_nonneg (zero_le_one.trans (freq_ge k)) _))
  refine ⟨N,fun k => c k + b k,fun k => add_nonneg (hc k) (hb k),?_,?_⟩
  · have hs' := (Equiv.neg (Label d)).summable_iff.mpr hs
    have ht' := (Equiv.neg (Label d)).summable_iff.mpr ht
    simpa only [c,b,Function.comp_def,Equiv.neg_apply,freq_neg,pow_add,add_mul,mul_add,mul_assoc,
      mul_comm,mul_left_comm] using (hs'.mul_left U).add (ht'.mul_left V)
  filter_upwards [hd,he,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h hd' he' (hp : 0 < h) (hh : h < 1)
  intro k l n
  let ξ := latticePoint h n
  let y := latticePoint h (n+k)
  have h₁ := (hd' (-k) l (n+k)).1
  have h₂ := (he' (-k) l (n+k)).2
  have hf : 0 ≤ freq l ^ N := pow_nonneg (zero_le_one.trans (freq_ge l)) _
  have hx : transposeMode (FourierTable a) h k ξ = conj (FourierTable a h (-k) y) := by
    unfold transposeMode ξ y; rw [lattice_add]
  have hy : transposeMode (FourierTable a) h k (latticePoint h (n+l)) =
      conj (FourierTable a h (-k) (latticePoint h (n+k+l))) := by
    unfold transposeMode; rw [add_right_comm n k l,lattice_add h (n+l) k]
  constructor
  · rw [hx,Complex.norm_conj]
    have hs : ‖FourierTable a h (-k) y‖ ≤ c k * symbolWeight r ξ :=
      (h₁.trans (mul_le_mul_of_nonneg_left (hu h hp hh.le k n) (hD _))).trans_eq
        (mul_assoc _ _ _).symm
    exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hb _)) (hw.pos ξ).le)
  · rw [hx,hy,← map_sub,Complex.norm_conj]
    have hs : ‖FourierTable a h (-k) (latticePoint h (n+k+l)) - FourierTable a h (-k) y‖ ≤
        h * b k * freq l ^ N * level (symbolWeight r) 1 ξ :=
      (h₂.trans (mul_le_mul_of_nonneg_left (hv h hp hh.le k n)
        (mul_nonneg (mul_nonneg hp.le (hE _)) hf))).trans_eq (by unfold b ξ; ring)
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hc _)) hp.le) hf) (hw.reduced.pos ξ).le)

end BroadEstimates
end BerryTabor.Toroidal.FourierLocal
