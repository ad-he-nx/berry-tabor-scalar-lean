module

public import BerryTabor.ConcentrationRapid
public import BerryTabor.RareRapidCore
public import Mathlib.Algebra.Module.ZLattice.Summable

@[expose] public section


/-!
# Summable majorants from rapid angular decay

A loss of one power more than the rank suffices for absolute
summability of any weighted derivative. The norm and matrix identities
then apply to the untruncated series.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Filter Topology Symbol
open scoped ComplexConjugate

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    {a b : Modes J E L}

theorem summable_weight (L : Submodule ℤ E) [DiscreteTopology L]
    {p : ℕ} (hp : Module.finrank ℤ L < p) :
    Summable fun k : L => ((1+‖k‖)^p)⁻¹ := by
  refine Summable.of_norm_bounded_eventually (ZLattice.summable_norm_pow_inv L p hp) ?_
  filter_upwards [eventually_cofinite_ne 0] with k hk
  rw [Real.norm_of_nonneg (by positivity),inv_pow]
  exact inv_anti₀ (pow_pos (norm_pos_iff.mpr hk) _) (pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_left zero_le_one) _)

theorem dominated (ha : RapidModes a) (n N : ℕ) :
    ∃ B : L → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ k j x,
      ‖iteratedFDeriv ℝ n (mode a k j) x‖ * (1+‖k‖)^N ≤ B k := by
  let p := Module.finrank ℤ L + 1
  obtain ⟨C,hC,hc⟩ := ha.decay n (N+p)
  refine ⟨fun k => C * ((1+‖k‖)^p)⁻¹,(summable_weight L (Nat.lt_succ_self _)).mul_left _,
    fun k => by positivity,fun k j x => ?_⟩
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact hc j x k

theorem controlled (ha : RapidModes a) : Controlled a := by
  simpa only [Controlled,norm_iteratedFDeriv_zero,pow_zero,mul_one,mode] using ha.dominated 0 0

variable (θ : ℝ → J → E) (h : ℝ)

theorem quant_summable (ha : RapidModes a) :
    Summable fun k : L => wave θ h k (mode a k) := ha.controlled.summable θ h

theorem quant_norm_le (ha : RapidModes a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : ℝ → J → E, ∀ h : ℝ, ‖quant θ h a‖ ≤ B :=
  ha.controlled.norm_le

theorem quant_bound (ha : RapidModes a) : Remainder 0 (fun h => quant θ h a) :=
  ha.controlled.remainder θ

theorem quant_entry (ha : RapidModes a) (j : J) (n k : L) :
    inner ℂ (e j (n+k)) ((quant θ h a) (e j n)) = a j (mid θ h k j n) k :=
  ha.controlled.entry θ h j n k

theorem quant_star (ha : RapidModes a) :
    star (quant θ h a) = quant θ h (adj a) := ha.controlled.adjoint θ h

theorem quant_add (ha : RapidModes a) (hb : RapidModes b) :
    quant θ h (a+b) = quant θ h a + quant θ h b := ha.controlled.linear θ h hb.controlled

theorem quant_smul (t : ℝ) (ha : RapidModes a) :
    quant θ h (t • a) = t • quant θ h a := by
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) t a,
    RCLike.real_smul_eq_coe_smul (K := ℂ) t (quant θ h a)]
  exact ha.controlled.homogeneous θ h t

theorem quant_finset {ι : Type*} (s : Finset ι) {a : ι → Modes J E L}
    (ha : ∀ i ∈ s, RapidModes (a i)) :
    quant θ h (∑ i ∈ s, a i) = ∑ i ∈ s, quant θ h (a i) :=
  Controlled.finset θ h s fun i hi => (ha i hi).controlled

end BerryTabor.Toroidal.RapidModes
