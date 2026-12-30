module

public import BerryTabor.ConcentrationGrowthDecay

@[expose] public section


/-!
# Quantizing the relative Taylor remainder

The Taylor formula is applied at every frequency. A summable majorant
allows the scalar error to be summed in relative operator norm uniformly in
the shifted lattice, even without compact support in the action.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower.Weight

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (Controlled)
open scoped ContDiff

variable {d k : ℕ} {H : Batch.FunctionSpace d} (W : Weight H) (A : SmoothLower d k) (hb : A.RelativeBounds W)

def coupling (θ : Offset d) (h : ℝ) : Operator d :=
  h • quant θ h (W.relative A h)

def approx (hb : A.RelativeBounds W) (h : ℝ) : Modes Unit (Space d) (lattice d) :=
  ∑ i ∈ Finset.range (order d - 1), h^i • (W.growing A hb).relative (i+1) h

private theorem controlled_smul {a : Modes Unit (Space d) (lattice d)} (ha : Controlled a)
    (t : ℝ) : Controlled (t • a) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact ha.smul _

private theorem quant_smul {a : Modes Unit (Space d) (lattice d)}
    (θ : Offset d) (h t : ℝ) (ha : Controlled a) :
    quant θ h (t • a) = t • quant θ h a := by
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) t a,
    RCLike.real_smul_eq_coe_smul (K := ℂ) t (quant θ h a)]
  exact ha.homogeneous θ h t

theorem approx_controlled {h : ℝ} (hh : |h| ≤ 1) : Controlled (W.approx A hb h) :=
  Controlled.sum _ fun i _ => controlled_smul ((W.growing A hb).controlled hh (i+1)) _

theorem approx_eq (θ : Offset d) {h : ℝ} (hh : |h| ≤ 1) :
    (W.growing A hb).coupling θ h = h • quant θ h (W.approx A hb h) := by
  let f (i : ℕ) := h^i • (W.growing A hb).relative (i+1) h
  have hc (i : ℕ) (_ : i ∈ Finset.range (order d - 1)) : Controlled (f i) :=
    controlled_smul ((W.growing A hb).controlled hh _) _
  unfold RapidModes.GrowingLower.coupling approx
  erw [Finset.sum_Ico_eq_sum_range,Controlled.finset θ h _ hc,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [f]
  rw [Nat.add_comm 1 i,quant_smul θ h _ ((W.growing A hb).controlled hh _)]
  rw [smul_smul,pow_succ']

theorem error_eq (θ : Offset d) {h : ℝ} (hh : |h| ≤ 1) :
    W.coupling A θ h - (W.growing A hb).coupling θ h =
      h • quant θ h (W.relative A h - W.approx A hb h) := by
  erw [coupling,W.approx_eq A hb θ hh,← smul_sub h (quant θ h (W.relative A h)) (quant θ h (W.approx A hb h))]
  congr 1
  apply sub_eq_iff_eq_add.mpr
  have ha := W.controlled A hb hh
  have hh := W.approx_controlled A hb hh
  rw [← (ha.minus hh).linear θ h hh,sub_add_cancel]

theorem short_bound :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ q, 0 ≤ B q) ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (j : Unit) x q,
        ‖(W.relative A h - W.approx A hb h) j x q‖ ≤ B q * h^(order d - 1) := by
  obtain ⟨B,hB,hB',he⟩ := W.pointwise A hb (order d - 2)
  refine ⟨B,hB,hB',fun h hh hm j x q => ?_⟩
  have ht := he h hh hm x q
  rw [show order d - 2 + 1 = order d - 1 by unfold order; omega] at ht
  simp only [approx,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
  exact ht

theorem remainder (θ : Offset d) :
    Remainder (order d) (W.coupling A θ - (W.growing A hb).coupling θ) := by
  obtain ⟨B,hB,hB',he⟩ := W.short_bound A hb
  refine ⟨∑' q, B q,tsum_nonneg hB',?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h (hh : 0 < h) (hm : h < 1)
  let a := W.relative A h - W.approx A hb h
  have hw (q : lattice d) : ‖wave θ h q (mode a q)‖ ≤ B q * h^(order d - 1) :=
    wave_norm_le θ h q (mul_nonneg (hB' _) (by positivity)) fun j x => he h hh hm.le j x q
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw
    (hB.mul_right (h^(order d - 1)))
  have ht := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hw (hB.mul_right _))
  rw [tsum_mul_right] at ht
  rw [Pi.sub_apply,W.error_eq A hb θ ((abs_of_pos hh).trans_le hm.le),norm_smul,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left ht hh.le).trans_eq ?_
  rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (by unfold order; omega)]

theorem negligible (θ : Offset d) :
    Tendsto (fun h => ‖W.coupling A θ h - (W.growing A hb).coupling θ h‖ / h^d)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  small_tail ((W.remainder A hb θ).weaken (by unfold order; omega : d+1 ≤ order d))

end BerryTabor.Toroidal.Angular.SmoothLower.Weight
