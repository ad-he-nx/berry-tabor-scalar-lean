module

public import BerryTabor.MatchingWaveGrowing
public import BerryTabor.MatchingWaveRelativeSpectral

@[expose] public section


/-!
# Uniform relative Fourier estimates

Moderateness of f+c absorbs the translation to the midpoint. The
resulting family of relative symbols admits summable mode majorants
of every order, uniformly in the Planck parameter.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes.GrowingLower

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification

variable {d : ℕ} {f : Point d → ℝ} (A : GrowingLower f) (θ : Offset d)

theorem weight_bound (i N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ k j x,
      ‖A.relative i h j x k‖ * (1+‖k‖)^N ≤ B := by
  obtain ⟨K,D,hD,hd⟩ := A.growth
  obtain ⟨C,hC,hc⟩ := A.decay i (N+K)
  refine ⟨C*D,by positivity,?_⟩
  intro h hh k j x
  let z := (h/2) • (k:Space d)
  let t := f (coord d (x-z))+A.c
  have ht : 0 < t := zero_lt_one.trans_le (A.pos _)
  have he : ‖coord d z‖ ≤ ‖k‖ := by
    refine (coord_small z).trans ?_
    rw [show z = (h/2) • (k:Space d) from rfl,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h₁ : f (coord d x)+A.c ≤ D * (1+‖k‖)^K * t := by
    have hu := hd (coord d (x-z)) (coord d z)
    rw [← map_add,sub_add_cancel] at hu
    refine hu.trans ?_
    change D * (1+‖coord d z‖)^K * t ≤ _
    gcongr
  change ‖t⁻¹ • A.a i j x k‖ * _ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),mul_assoc,inv_mul_le_iff₀ ht]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+‖k‖)^K)
  rw [mul_assoc,← pow_add]
  exact ((hc j x k).trans (mul_le_mul_of_nonneg_left h₁ hC)).trans (le_of_eq (by ring))

theorem dominated (i N : ℕ) :
    ∃ B : lattice d → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ k j x,
      ‖A.relative i h j x k‖ * (1+‖k‖)^N ≤ B k := by
  let p := Module.finrank ℤ (lattice d) + 1
  obtain ⟨C,hC,hc⟩ := A.weight_bound i (N+p)
  refine ⟨fun k => C * ((1+‖k‖)^p)⁻¹,(summable_weight _ (Nat.lt_succ_self _)).mul_left _,
    fun k => by positivity,fun h hh k j x => ?_⟩
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact hc h hh k j x

theorem controlled {h : ℝ} (hh : |h| ≤ 1) (i : ℕ) : Controlled (A.relative i h) := by
  obtain ⟨B,hB,hB',hb⟩ := A.dominated i 0
  exact ⟨B,hB,hB',by simpa only [pow_zero,mul_one] using hb h hh⟩

theorem small : ∀ᶠ h : ℝ in 𝓝[>] 0, |h| ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with h (hh : 0 < h) (hh' : h < 1)
  exact (abs_of_pos hh).le.trans hh'.le

theorem bound (i : ℕ) : Remainder 0 (fun h => quant θ h (A.relative i h)) := by
  obtain ⟨B,hB,hB',hb⟩ := A.dominated i 0
  refine ⟨∑' k, B k,tsum_nonneg hB',?_⟩
  filter_upwards [small] with h hh
  have he (k) : ‖wave θ h k (mode (A.relative i h) k)‖ ≤ B k :=
    wave_norm_le θ h k (hB' k) (by simpa only [mode,pow_zero,mul_one] using hb h hh k)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hB
  rw [pow_zero,mul_one]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum he hB)

theorem coupling_bound : Remainder 1 (A.coupling θ) := by
  have he : A.coupling θ =
      ∑ i ∈ Finset.Ico 1 (order d), liftPower i (fun h => quant θ h (A.relative i h)) := by
    funext h
    simp only [coupling,Finset.sum_apply,liftPower]
  rw [he]
  refine Remainder.sum _ fun i hi => (lift_order i (A.bound θ i)).weaken ?_
  exact (Finset.mem_Ico.mp hi).1
theorem retained_error (i K : ℕ) :
    Remainder K ((fun h => quant θ h (A.relative i h)) - fun h => short θ h (A.relative i h)) := by
  obtain ⟨B,hB,hB',hb⟩ := A.dominated i K
  refine ⟨∑' k, B k,tsum_nonneg hB',?_⟩
  filter_upwards [self_mem_nhdsWithin,small] with h (hh : 0 < h) hu
  let a := A.relative i h
  let b := a - retain h a
  have ha : Controlled a := A.controlled hu i
  have he : quant θ h a - short θ h a = quant θ h b := by
    apply sub_eq_iff_eq_add.mpr
    rw [short,← (ha.minus (ha.retain h)).linear θ h (ha.retain h),sub_add_cancel]
  have hw (k : lattice d) : ‖wave θ h k (mode b k)‖ ≤ B k * h^K := by
    apply wave_norm_le θ h k (mul_nonneg (hB' k) (pow_nonneg hh.le _))
    intro j x
    by_cases hk : |h| * ‖k‖ ≤ 1
    · simp only [b,mode,Pi.sub_apply,retain,ite_eq_left hk,sub_self,norm_zero]
      exact mul_nonneg (hB' k) (pow_nonneg hh.le K)
    have hk' : 1 ≤ (1+‖k‖)*h := by
      rw [abs_of_pos hh] at hk
      linarith
    simp only [b,mode,Pi.sub_apply,retain,ite_eq_right hk,sub_zero]
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := K) hk')).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb h hu k j x) (pow_nonneg hh.le K)
  rw [Pi.sub_apply,he,quant,← tsum_mul_right]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw (hB.mul_right (h^K))
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hw (hB.mul_right _))

theorem coupling_error (K : ℕ) : Remainder K (A.coupling θ - A.shortCoupling θ) := by
  let R (i : ℕ) := (fun h => quant θ h (A.relative i h)) - fun h => short θ h (A.relative i h)
  have he : A.coupling θ - A.shortCoupling θ =
      ∑ i ∈ Finset.Ico 1 (order d), liftPower i (R i) := by
    funext h
    simp only [Pi.sub_apply,coupling,shortCoupling,Finset.sum_apply,liftPower,R,
      smul_sub,Finset.sum_sub_distrib]
  rw [he]
  exact Remainder.sum _ fun i _ =>
    (lift_order i (A.retained_error θ i K)).weaken (by omega)

end BerryTabor.Toroidal.RapidModes.GrowingLower
