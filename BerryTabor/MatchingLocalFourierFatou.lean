module

public import BerryTabor.MatchingLocalFourierScale

@[expose] public section


/-!
# Removing the Fourier regularization

Uniform bounds are tested first on each finite set of modes. This proves
membership in the full unbounded weighted domain by Hilbert synthesis.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}

variable {p : Point d → ℝ} {M t h : ℝ} {u : Vec d} {j m : ℕ}

theorem diagonal_bounded (hp : ∀ x, 0 ≤ p x) (hM : 0 ≤ M) (hb : ∀ x, p x ≤ M)
    (h : ℝ) (u : Vec d) : ∃ w, Diagonal p h u w ∧ ‖w‖ ≤ M*‖u‖ :=
  diagonal (a := fun n => (p (latticePoint h n):ℂ)) hM
    (fun _ => (Complex.norm_of_nonneg (hp _)).trans_le (hb _)) u

theorem smooth_level (hp : ∀ x, 0 < p x) (hM : 0 ≤ M) (hb : ∀ x, level p m x ≤ M)
    (ht : 0 < t) (ht' : t ≤ 1) (j : ℕ) {u' : Vec d} (hu : Diagonal (scale j m t) h u u') :
    ∃ w, Diagonal p h u' w := by
  have he (x : Point d) : damp t x ≤ t⁻¹ * damp 1 x := by
    simp only [damp,one_mul,← mul_inv]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  have hc (x) : p x * scale j m t x ≤ t⁻¹ ^ m * M := by
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (pow_nonneg (damp_pos ht.le x).le m) (decay_le j x)) (hp x).le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (damp_pos ht.le x).le (he x) m) (hp x).le).trans ?_
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb x) (by positivity)
  obtain ⟨w,hw,_⟩ := diagonal_bounded (p := fun x => p x * scale j m t x)
    (fun x => mul_nonneg (hp x).le (scale_pos j m ht.le x).le) (by positivity) hc h u
  exact ⟨w,fun n => by rw [hw,hu,Complex.ofReal_mul,mul_assoc]⟩

theorem diagonal_closed (hM : 0 ≤ M) (m : ℕ)
    (he : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w, Diagonal (fun x => p x * scale j m t x) h u w ∧
      ‖w‖ ≤ M) :
    ∃ w, Diagonal (level p j) h u w ∧ ‖w‖ ≤ M := by
  let v (k : Label d) := (level p j (latticePoint h k):ℂ) * coeff u k
  let z (k : Label d) (t : ℝ) :=
    ((p (latticePoint h k) * scale j m t (latticePoint h k):ℝ):ℂ) * coeff u k
  have hlim (k) : Tendsto (z k) (𝓝[>] 0) (𝓝 (v k)) :=
    ((scale_limit j m _).const_mul _).ofReal.mul_const _
  have hs (s : Finset (Label d)) : ∑ k ∈ s, ‖v k‖ ^ 2 ≤ M^2 := by
    apply le_of_tendsto (tendsto_finsetSum (f := fun k t => ‖z k t‖^2) s
      (fun k _ => (hlim k).norm.pow _))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with t (ht : 0 < t) (ht' : t < 1)
    obtain ⟨w,hw,hn⟩ := he t ht ht'.le
    have hu := Matching.parseval mFourierBasis w
    have hv (k) : z k t = inner ℂ (mFourierBasis k) w := (hw k).symm
    simp_rw [hv]
    exact (hu.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans
      (hu.tsum_eq.trans_le (pow_le_pow_left₀ (norm_nonneg _) hn _))
  have hs' : Memℓp v 2 := memℓp_gen (by
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    exact summable_of_sum_le (fun _ => sq_nonneg _) hs)
  let w := mFourierBasis.repr.symm (⟨v,hs'⟩ : lp (fun _ : Label d => ℂ) 2)
  have hw (k) : inner ℂ (mFourierBasis k) w = v k := by
    rw [← HilbertBasis.repr_apply_apply]
    unfold w
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  refine ⟨w,hw,(sq_le_sq₀ (norm_nonneg _) hM).mp ?_⟩
  rw [← (Matching.parseval mFourierBasis w).tsum_eq]
  simp_rw [hw]
  exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hs

end BerryTabor.Toroidal.FourierLocal
