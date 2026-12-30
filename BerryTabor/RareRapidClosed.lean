module

public import BerryTabor.RareRapidDomination
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section


/-!
# Closure of smooth rapidly decreasing harmonics under Weyl products

Every weighted derivative admits an absolutely summable majorant on
pairs. Restriction to pairs with a prescribed sum is injective, so the
same total bound works at each output frequency. Compact support follows
from locality of the coefficient at the expansion point.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {a b : Modes J E L}

theorem interaction_zero {f g : J → E → ℂ} {j : J} {x : E}
    (hf : f j =ᶠ[𝓝 x] 0) (k l : E) (i : ℕ) :
    interaction i f g k l 0 j x = 0 := by
  induction i generalizing f g with
  | zero =>
    rw [interaction,convolution_zero,Pi.mul_apply,Pi.mul_apply,hf.eq_of_nhds,Pi.zero_apply,zero_mul]
  | succ i ih =>
    have hd : directional f ((1/2 : ℝ) • l) j =ᶠ[𝓝 x] 0 := by
      filter_upwards [hf.fderiv (𝕜 := ℝ)] with y hy
      rw [directional,hy,fderiv_zero]
      rfl
    rw [interaction,Pi.add_apply,Pi.add_apply,Pi.add_apply,ih hd,ih hf,zero_add]

theorem Uniform.productTerm (ha : Uniform a) (b : Modes J E L) (i : ℕ) :
    Uniform (productTerm a b i) := by
  intro j
  obtain ⟨K,hK,h⟩ := ha j
  refine ⟨K,hK,fun q x hx => ?_⟩
  rw [RapidModes.productTerm]
  refine (tsum_congr (g := fun _ => 0) fun k => ?_).trans tsum_zero
  have he : mode a k j =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact h k y hy
  rw [term,Pi.smul_apply,Pi.smul_apply,interaction_zero he,smul_zero]

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem term_sum (ha : RapidModes a) (hb : RapidModes b) (i : ℕ) (q : L) (j : J) :
    ContDiff ℝ ∞ (mode (productTerm a b i) q j) ∧
    ∀ n : ℕ, iteratedFDeriv ℝ n (mode (productTerm a b i) q j) =
      fun x => ∑' k : L,
        iteratedFDeriv ℝ n (term (mode a k) (mode b (q-k)) k ((q-k):L) i j) x := by
  choose B hB _ hb' using fun n => ha.term_dominated hb i n 0
  simp only [pow_zero,mul_one] at hb'
  let u : L → L × L := fun k => (k,q-k)
  have hu : Function.Injective u := fun _ _ h => congrArg Prod.fst h
  let v : ℕ → L → ℝ := fun n => B n ∘ u
  let F : L → E → ℂ := fun k => term (mode a k) (mode b (q-k)) k ((q-k):L) i j
  have hF (k : L) : ContDiff ℝ ∞ (F k) :=
    ((ha.good k).term_good (hb.good (q-k)) _ _ _).smooth j
  have hv (n : ℕ) (_ : (n : ℕ∞) ≤ ⊤) : Summable (v n) := (hB n).comp_injective hu
  have hd (n : ℕ) (k : L) (x : E) (_ : (n : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ n (F k) x‖ ≤ v n k := hb' n _ _ j x
  exact ⟨contDiff_tsum hF hv hd,fun n => iteratedFDeriv_tsum hF hv hd (le_top (a := (n : ℕ∞)))⟩

theorem productTerm_rapid (ha : RapidModes a) (hb : RapidModes b) (hua : Uniform a) (i : ℕ) :
    RapidModes (productTerm a b i) where
  good q := by
    refine ⟨fun j => (ha.term_sum hb i q j).1,fun j => ?_⟩
    obtain ⟨K,hK,h⟩ := hua.productTerm b i j
    exact HasCompactSupport.intro hK (h q)
  decay n N := by
    obtain ⟨C,hC,hC',hc⟩ := ha.term_dominated hb i n N
    refine ⟨∑' p, C p,tsum_nonneg hC',fun j x q => ?_⟩
    rw [(ha.term_sum hb i q j).2 n]
    let F (k : L) := iteratedFDeriv ℝ n
      (term (mode a k) (mode b (q-k)) k ((q-k):L) i j) x
    let u : L → L × L := fun k => (k,q-k)
    have hu : Function.Injective u := fun _ _ h => congrArg Prod.fst h
    have hh (k : L) : ‖F k‖ * (1+‖q‖)^N ≤ C (u k) := by
      have h := hc k (q-k) j x
      rw [add_sub_cancel] at h
      exact h
    have hs : Summable fun k => ‖F k‖ := by
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hC.comp_injective hu)
      exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right
        (norm_nonneg _)))).trans (hh k)
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) (by positivity)).trans ?_
    rw [← tsum_mul_right]
    exact (hs.mul_right _).tsum_le_tsum_of_inj u hu (fun p _ => hC' p) hh hC

end BerryTabor.Toroidal.RapidModes
