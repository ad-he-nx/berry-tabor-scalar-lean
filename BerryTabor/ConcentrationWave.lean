module

public import BerryTabor.Modes

@[expose] public section


/-!
# Adjoint and homological solve for finite toroidal symbols

The real even cutoff removes the apparent pole, including at the zero
mode. Dividing by the signed frequency and conjugating at the opposite
mode turns a Hermitian coefficient into a skew coefficient.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Symbol Set
open scoped ContDiff ComplexConjugate Classical

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {a : Modes J E L} {freq : J → E → E}

def adj (a : Modes J E L) : Modes J E L := fun j x k => conj (a j x (-k))

omit [InnerProductSpace ℝ E] in
private theorem mode_zero {k : L} (h : mode a k = 0) (j : J) (x : E) :
    a j x k = 0 := congrFun (congrFun h j) x

theorem Nice.bound (ha : Nice a) (n : ℕ) [Fintype J] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x (k : L), ‖a j x k‖ * ‖k‖ ^ n ≤ B := by
  obtain ⟨s,hs⟩ := ha.finite
  choose B hB hb using fun k => (ha.good k).bound
  have hp (k : L) : 0 ≤ B k * ‖k‖ ^ n :=
    mul_nonneg (hB k) (pow_nonneg (norm_nonneg k) n)
  have he := Finset.sum_nonneg (s := s) (fun k _ => hp k)
  refine ⟨_,he,fun j x k => ?_⟩
  by_cases hk : k ∈ s
  · exact (mul_le_mul_of_nonneg_right (hb k j x) (pow_nonneg (norm_nonneg _) _)).trans
      (Finset.single_le_sum (fun i _ => hp i) hk)
  rw [mode_zero (hs k hk),norm_zero,zero_mul]
  exact he

theorem Nice.adj (ha : Nice a) : Nice (adj a) where
  good k := by
    refine ⟨fun j => ?_,fun j => ?_⟩
    · exact Complex.conjCLE.contDiff.comp ((ha.good (-k)).smooth j)
    exact ((ha.good (-k)).compact j).comp_left (g := conj) (map_zero _)
  finite := by
    obtain ⟨s,hs⟩ := ha.finite
    refine ⟨s.image (fun k => -k),fun k hk => ?_⟩
    have hh : -k ∉ s := fun h => hk (Finset.mem_image.mpr ⟨-k,h,neg_neg _⟩)
    funext j x
    exact (congrArg (conj : ℂ → ℂ) (mode_zero (hs _ hh) j x)).trans (map_zero _)

theorem Nice.principal {H : J → E → ℝ} (L : Submodule ℤ E)
    (hs : ∀ j, ContDiff ℝ ∞ (H j)) (hc : ∀ j, HasCompactSupport (H j)) :
    Nice (Symbol.principal H L) := by
  have he (k : L) (hk : k ≠ 0) : mode (Symbol.principal H L) k = 0 := by
    have hz : (k : E) ≠ 0 := fun h => hk (Subtype.ext h)
    funext j x
    simp [mode,Symbol.principal,hz]
  refine ⟨fun k => ?_,{0},fun k hk => he k (by simpa using hk)⟩
  by_cases hk : k = 0
  · subst k
    rw [show mode (Symbol.principal H L) 0 = (fun j x => (H j x : ℂ)) by
      funext j x; simp [mode,Symbol.principal]]
    exact ⟨fun j => Complex.ofRealCLM.contDiff.comp (hs j),
      fun j => (hc j).comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩
  rw [he k hk]
  exact Good.zero _ _

theorem Nice.multiplier (ha : Nice a) (hfreq : ∀ j, ContDiff ℝ ∞ (freq j))
    (δ : ℝ) (τ : ℕ) : Nice (multiplier freq δ τ a) where
  good k := by
    refine ⟨fun j => ?_,fun j => ?_⟩
    · have hξ : ContDiff ℝ ∞ (fun x => divisor freq j x k) :=
        (innerSL ℝ (k : E)).contDiff.comp (hfreq j)
      exact contDiff_const.mul (smooth_solve ((ha.good k).smooth j) hξ δ ‖k‖ τ)
    refine ((ha.good k).compact j).mono (fun x hx hz => hx ?_)
    change a j x k = 0 at hz
    simp [mode,Symbol.multiplier,hz,Matching.generator]
  finite := by
    obtain ⟨s,hs⟩ := ha.finite
    refine ⟨s,fun k hk => ?_⟩
    funext j x
    simp [mode,Symbol.multiplier,mode_zero (hs k hk),Matching.generator]

theorem adj_multiplier (ha : adj a = a) (freq : J → E → E) (δ : ℝ) (τ : ℕ) :
    adj (multiplier freq δ τ a) = -multiplier freq δ τ a := by
  funext j x k
  have he : a j x (-k) = star (a j x k) := by
    have hh : star (a j x (-k)) = a j x k := congrFun (congrFun (congrFun ha j) x) k
    exact (star_star _).symm.trans (congrArg star hh)
  have hn : divisor freq j x (-k : L) = -divisor freq j x k := by
    simp [divisor]
  change star (multiplier freq δ τ a j x (-k)) = -multiplier freq δ τ a j x k
  rw [multiplier,multiplier,he,hn,norm_neg,scaled_even,Matching.generator_conj]
  simp

end BerryTabor.Toroidal

