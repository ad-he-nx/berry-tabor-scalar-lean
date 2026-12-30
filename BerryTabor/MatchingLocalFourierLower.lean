module

public import BerryTabor.MatchingLocalFourier

@[expose] public section


/-!
# A uniform lower spectral bound from frozen ellipticity

The graph comparison at one fixed accuracy gives coercivity of every
large positive real shift. The compact graph projection supplies a
discrete eigenbasis. The same coercivity rules out all eigenvalues
below the chosen threshold.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierFrame

open MeasureTheory Set Topology Filter Matching
open scoped ComplexConjugate NNReal

variable {J κ E Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype J] (F : FourierFrame J κ Y E)
    {P : Y →ₗ.[ℂ] Y} {q : J → κ → ℝ} {M R : ℝ}

omit [Fintype J] [CompleteSpace E] in
theorem diagonal_lower (b : HilbertBasis κ ℂ E) {u z : E} {f : κ → ℝ}
    (hz : ∀ k, inner ℂ (b k) z = (f k : ℂ) * inner ℂ (b k) u)
    (hR : 0 ≤ R) (hf : ∀ k, R/2 ≤ f k + R) :
    (R/2)^2 * ‖u‖^2 ≤ ‖z + (R:ℂ) • u‖^2 := by
  refine hasSum_le ?_ ((parseval b u).mul_left ((R/2)^2))
    (parseval b (z + (R:ℂ) • u))
  intro k
  rw [inner_add_right,inner_smul_right,hz,← add_mul,← Complex.ofReal_add,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((hf k).trans (le_abs_self _)) _) (sq_nonneg _)

omit [Fintype J] [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem add_sq (u v : E) : ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  linarith only [sq_nonneg (‖u‖-‖v‖)]

theorem coercive (he : F.Estimate P q (1/64))
    (hl : ∀ j k, -M ≤ q j k) (hm : 2*M ≤ R) (hr : 8 ≤ R) (v : P.domain) :
    ‖(v:Y)‖ ≤ ‖P v + (R:ℂ) • (v:Y)‖ := by
  obtain ⟨z,hz,herr⟩ := he v
  let y := P v + (R:ℂ) • (v:Y)
  have hR : 0 ≤ R := by linarith
  have hh (j) : (R/2)^2 * ‖F.channel j (v:Y)‖^2 ≤
      2 * ‖z j - F.channel j (P v)‖^2 + 2 * ‖F.channel j y‖^2 := by
    refine (diagonal_lower F.basis (hz j) hR (fun k => by linarith [hl j k])).trans ?_
    have h := add_sq (z j - F.channel j (P v)) (F.channel j y)
    unfold y at h ⊢
    simpa only [map_add,map_smul,← add_assoc,sub_add_cancel] using h
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,F.square,
    F.square] at hu
  have hv : ‖P v‖^2 ≤ 2*‖y‖^2 + 2*(R*‖(v:Y)‖)^2 := by
    have h := add_sq y (-((R:ℂ) • (v:Y)))
    rw [norm_neg,norm_smul,Complex.norm_of_nonneg hR] at h
    simpa only [y,add_neg_cancel_right] using h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change _ ≤ ‖y‖^2
  have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hr 2)
    (sq_nonneg ‖(v:Y)‖)
  linarith only [hu,herr,hv,hg,sq_nonneg ‖(v:Y)‖]

end BerryTabor.Toroidal.FourierFrame
