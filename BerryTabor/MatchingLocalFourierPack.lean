module

public import BerryTabor.MatchingLocalFourierSymbol

@[expose] public section


/-! # L² sums over a finite square partition -/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

local instance instPackCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instPackProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {K : Type} [Fintype K]

def pack (u : K → Vec d) : PiLp 2 (fun _ : K => Vec d) := WithLp.toLp 2 u

theorem pack_sq (u : K → Vec d) :
    ‖pack u‖^2 = ∑ j, ‖u j‖^2 := PiLp.norm_sq_eq_of_L2 _ _

theorem pack_bound {u v : K → Vec d} {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ j, ‖u j‖ ≤ C * ‖v j‖) : ‖pack u‖ ≤ C * ‖pack v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [pack_sq,mul_pow,pack_sq,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (hu j) 2).trans_eq
    (mul_pow _ _ _)

theorem pack_constant (u : Vec d) :
    ‖pack (fun _ : K => u)‖ = Real.sqrt (Fintype.card K) * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [pack_sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

omit [Fintype K] in
theorem pack_sum {ι : Type} {v : ι → K → Vec d} {u : K → Vec d}
    (h : ∀ j, HasSum (fun i => v i j) (u j)) :
    HasSum (fun i => pack (v i)) (pack u) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : K => Vec d)).symm.toContinuousLinearMap.hasSum
    (show HasSum v u from Pi.hasSum.mpr h)

def cut (B : Windows d K) (j : K) := (B.cut j).op volume

theorem cut_norm (B : Windows d K) (v : Vec d) :
    ‖pack (fun j => cut B j v)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pack_sq]
  simp_rw [l2_sq]
  rw [← integral_finsetSum _ (fun j _ => l2_integrable (cut B j v))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun j => (B.cut j).op_apply v)] with t ht
  simp only [cut,ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    ← Finset.sum_mul,B.square,one_mul]

theorem cut_modulate_bound (B : Windows d K) (j : K) (k : Label d)
    {r : ℝ} (_hr : 0 ≤ r)
    (hb : ∀ t, (B.cut j).val t ≠ 0 → ‖mFourier k t - mFourier k (B.center j)‖ ≤ r)
    (v : Vec d) : ‖cut B j (mFourier k (B.center j) • v - modulate k v)‖ ≤
      r * ‖cut B j v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(B.cut j).op_apply (mFourier k (B.center j) • v - modulate k v),
    (B.cut j).op_apply v,Lp.coeFn_sub (mFourier k (B.center j) • v) (modulate k v),
    Lp.coeFn_smul (mFourier k (B.center j)) v,modulate_apply k v] with t hu hv h₁ h₂ h₃
  rw [cut,hu,hv,h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul,← sub_mul,norm_mul,
    norm_mul,norm_mul,norm_sub_rev,mul_left_comm r]
  by_cases h : (B.cut j).val t = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb t h) (norm_nonneg _))
    (norm_nonneg _)

end BerryTabor.Toroidal.FourierLocal
