module

public import BerryTabor.ConcentrationRapidDecay
public import BerryTabor.RareRapid
public import BerryTabor.RapidBase

@[expose] public section


/-!
# An action-local approximation to a rapid angular series

Keeping all harmonics with |h| ‖k‖ ≤ 1 limits the displacement of a
basis state to at most one action unit. Every polynomial power of h
bounds the discarded tail in operator norm, uniformly over shifts.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Set Topology Symbol
open scoped Classical ComplexConjugate

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} (θ : ℝ → J → E) {a : Modes J E L}

def retain (h : ℝ) (a : Modes J E L) : Modes J E L :=
  fun j x k => if |h| * ‖k‖ ≤ 1 then a j x k else 0

def short (h : ℝ) (a : Modes J E L) : Op J L := quant θ h (retain h a)

theorem retained (ha : RapidModes a) (h : ℝ) : RapidModes (retain h a) where
  good k := by
    by_cases hk : |h| * ‖k‖ ≤ 1
    · rw [show mode (retain h a) k = mode a k by funext j x; exact ite_eq_left hk]
      exact ha.good k
    rw [show mode (retain h a) k = 0 by funext j x; exact ite_eq_right hk]
    exact Good.zero _ _
  decay n N := by
    obtain ⟨B,hB,hb⟩ := ha.decay n N
    refine ⟨B,hB,fun j x k => ?_⟩
    by_cases hk : |h| * ‖k‖ ≤ 1
    · rw [show mode (retain h a) k = mode a k by funext j x; exact ite_eq_left hk]
      exact hb j x k
    rw [show mode (retain h a) k = 0 by funext j x; exact ite_eq_right hk,
      Pi.zero_apply,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,zero_mul]
    exact hB

omit [NormedSpace ℝ E] in
theorem retain_adjoint (h : ℝ) (a : Modes J E L) :
    Toroidal.adj (retain h a) = retain h (Toroidal.adj a) := by
  funext j x k
  simp only [Toroidal.adj,retain,norm_neg]
  split <;> simp

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem short_sa (h : ℝ) (ha : RapidModes a) (he : Toroidal.adj a = a) :
    IsSelfAdjoint (short θ h a) := by
  change star (quant θ h (retain h a)) = quant θ h (retain h a)
  rw [quant_star θ h (ha.retained h),retain_adjoint,he]

theorem short_norm_le (K : ℕ) (ha : RapidModes a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : ℝ → J → E) (h : ℝ), 0 < h →
      ‖quant θ h a - short θ h a‖ ≤ C * h^K := by
  obtain ⟨B,hB,hB',hb⟩ := ha.dominated 0 K
  simp only [norm_iteratedFDeriv_zero,mode] at hb
  refine ⟨∑' k, B k,tsum_nonneg hB',fun θ h hh => ?_⟩
  let b := a - retain h a
  have he : quant θ h a - short θ h a = quant θ h b := by
    apply sub_eq_iff_eq_add.mpr
    rw [short,← quant_add θ h (ha.sub (ha.retained h)) (ha.retained h),sub_add_cancel]
  have hw (k : L) : ‖wave θ h k (mode b k)‖ ≤ B k * h^K := by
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
    exact mul_le_mul_of_nonneg_right (hb k j x) (pow_nonneg hh.le K)
  rw [he,quant,← tsum_mul_right]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw (hB.mul_right (h^K))
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hw (hB.mul_right _))

theorem short_error (K : ℕ) (ha : RapidModes a) :
    Remainder K ((fun h => quant θ h a) - fun h => short θ h a) := by
  obtain ⟨C,hC,hc⟩ := ha.short_norm_le K
  exact ⟨C,hC,(show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono (hc θ)⟩

end BerryTabor.Toroidal.RapidModes
