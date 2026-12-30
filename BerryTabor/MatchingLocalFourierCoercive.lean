module

public import BerryTabor.MatchingLocalFourierPack

@[expose] public section


/-!
# Elliptic estimates in the localized Fourier representation

The weighted graph bound is derived by absorption. In particular a
lower-order remainder is allowed to be O(h) relative to an initially
uncontrolled weighted domain norm.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff Classical

variable {d : ℕ} {K : Type} [Fintype K]

theorem absorption {C M η : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {w g z : ℝ}, 0 ≤ w → 0 ≤ g →
      z ≤ 2*ρ*w + ρ*g → w ≤ 1/2*w + C*(z + M*g) → z ≤ η*g := by
  let ρ := min (1/(8*C)) (η/(2*(4*C*M+1)))
  have hp : 0 < ρ := by unfold ρ; positivity
  have hc : ρ*(8*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have he : ρ*(2*(4*C*M+1)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ρ,hp,?_⟩
  intro w g z hw hg hz hu
  by_cases hn : z ≤ 0
  · exact hn.trans (mul_nonneg hη.le hg)
  have hb := mul_le_mul_of_nonneg_left hu hp.le
  have h₁ := mul_le_mul_of_nonneg_right hc (le_of_not_ge hn)
  have h₂ := mul_le_mul_of_nonneg_right he hg
  linarith only [h₁,h₂,hb,hz]

theorem weighted_bound {p q : Point d → ℝ} {C c h : ℝ} (hC : 0 < C)
    (hp : ∀ ξ, 0 < p ξ) (he : ∀ ξ, p ξ ≤ C * (q ξ + c))
    {u w z : Vec d} (hw : Diagonal p h u w) (hz : Diagonal q h u z) :
    ‖w‖ ≤ C * ‖z + (c:ℂ) • u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
  rw [mul_pow]
  refine hasSum_le ?_ (Matching.parseval mFourierBasis w)
    ((Matching.parseval mFourierBasis (z + (c:ℂ) • u)).mul_left (C ^ 2))
  intro n
  have heq : coeff (z + (c:ℂ) • u) n =
      ((q (latticePoint h n) + c:ℝ):ℂ) * coeff u n := by
    have hu := hz n
    unfold coeff at hu ⊢
    rw [inner_add_right,inner_smul_right,hu,Complex.ofReal_add,add_mul]
  change ‖coeff w n‖^2 ≤ C^2 * ‖coeff _ n‖^2
  rw [heq,hw,norm_mul,norm_mul,Complex.norm_of_nonneg (hp _).le,Complex.norm_real,
    Real.norm_eq_abs,← mul_pow,← mul_assoc]
  apply pow_le_pow_left₀ (mul_nonneg (hp _).le (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right ((he _).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)) (norm_nonneg _)

theorem weighted_windows (A : Principal d) (B : Windows d K)
    {C c h : ℝ} (hC : 0 < C) (hc : 0 ≤ c)
    (he : ∀ t ξ, A.weight ξ ≤ C * (A.val t ξ + c))
    {u w v : Vec d} {z z' : K → Vec d}
    (hz : ∀ j, Diagonal (A.val (B.center j)) h (cut B j u) (z j))
    (hz' : ∀ j, Diagonal A.weight h (cut B j u) (z' j))
    (hsmall : ‖pack (fun j => z' j - cut B j w)‖ ≤ 1/2 * ‖w‖) :
    ‖w‖ ≤ 1/2*‖w‖ + C*(‖pack (fun j => z j - cut B j v)‖ + (‖v‖ + c*‖u‖)) := by
  let U := pack (fun j => cut B j u)
  let V := pack (fun j => cut B j v)
  have hq : ‖pack z'‖ ≤ C*‖pack z + (c:ℂ) • U‖ :=
    pack_bound (v := fun j => z j + (c:ℂ) • cut B j u) hC.le
      (fun j => weighted_bound hC A.pos (he _) (hz' j) (hz j))
  have hl : ‖w‖ ≤ ‖pack z' - pack (fun j => cut B j w)‖ + ‖pack z'‖ := by
    simpa only [sub_sub_cancel,cut_norm] using
      norm_sub_le (pack z') (pack z' - pack (fun j => cut B j w)) |>.trans_eq (add_comm _ _)
  have hv : ‖pack z + (c:ℂ) • U‖ ≤ ‖pack z - V‖ + (‖v‖ + c*‖u‖) := by
    have hb := norm_add_le (pack z - V) (V + (c:ℂ) • U)
    rw [← add_assoc,sub_add_cancel] at hb
    refine hb.trans (add_le_add le_rfl ((norm_add_le _ _).trans_eq ?_))
    rw [norm_smul,Complex.norm_of_nonneg hc]
    simp only [U,V,cut_norm]
  exact hl.trans (add_le_add hsmall (hq.trans (mul_le_mul_of_nonneg_left hv hC.le)))

end BerryTabor.Toroidal.FourierLocal
