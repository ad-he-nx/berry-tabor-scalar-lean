module

public import BerryTabor.MatchingWaveRelative

@[expose] public section


/-!
# Self-adjointness, compact resolvent and discrete spectrum for a small relative perturbation
-/

noncomputable section

namespace BerryTabor.Toroidal

open Matching Set
open scoped Classical

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {b : HilbertBasis κ ℂ H} {q : κ → ℝ} {c : ℝ} {B : H →L[ℂ] H}

theorem selfAdjoint_of_shift_surjective {P : H →ₗ.[ℂ] H}
    (hd : Dense (P.domain : Set H)) (hp : P.IsFormalAdjoint P)
    (hs : ∀ x : H, ∃ y : P.domain, P y + (c : ℂ) • (y : H) = x) : IsSelfAdjoint P := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  have hle := hp.le_adjoint hd
  apply le_antisymm _ hle
  refine ⟨?_,fun _ _ hxy => (hle.2 hxy.symm).symm⟩
  intro x hx
  let v : P.adjoint.domain := ⟨x,hx⟩
  obtain ⟨y,hy⟩ := hs (P.adjoint v + (c : ℂ) • x)
  have he : x = (y : H) := by
    apply ext_inner_left ℂ
    intro w
    obtain ⟨z,hz⟩ := hs w
    rw [← hz,inner_add_left,inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,
      hp z y]
    have h := (LinearPMap.adjoint_isFormalAdjoint hd).symm z v
    change inner ℂ (P z) x = _ at h
    rw [h,← inner_smul_right,← inner_smul_right,← inner_add_right,← inner_add_right,hy]
  exact he.symm ▸ y.property

theorem Balanced.compact (hb : Balanced b q c B)
    (ha : ∀ R : ℝ, {i | q i ≤ R}.Finite) (hc : ∀ i, 1 ≤ q i + c)
    (hn : ‖B‖ < 1) :
    IsSelfAdjoint (relativeSum b q c B) ∧
      ∃ K : H →L[ℂ] H, Inverts (relativeSum b q c B) c K := by
  obtain ⟨L,hk,_,he⟩ := diagonal_inverse b ha zero_lt_one hc
  let M := 1 + B
  have hu : IsUnit M := by
    have hh : ‖-B‖ < 1 := by rwa [norm_neg]
    simpa [M] using isUnit_one_sub_of_norm_lt_one hh
  let K := L * Ring.inverse M
  have hr (x : H) : ∃ hx : K x ∈ (relativeSum b q c B).domain,
      relativeSum b q c B ⟨K x,hx⟩ + (c : ℂ) • K x = x := by
    let y := Ring.inverse M x
    obtain ⟨hy,hf⟩ := he y
    have hid : y + B y = x := DFunLike.congr_fun (Ring.mul_inverse_cancel M hu) x
    refine ⟨hy,?_⟩
    have hw : weighted b q c ⟨K x,hy⟩ = y := hf
    erw [relative_shift,hw,hid]
  have hp := selfAdjoint_of_shift_surjective (P := relativeSum b q c B) (c := c) (multiplier_dense b q) hb.formal
    (fun x => ⟨⟨K x,(hr x).choose⟩,(hr x).choose_spec⟩)
  exact ⟨hp,K,inverts_of_right hp (hk.comp_clm (Ring.inverse M)) hr⟩

omit [CompleteSpace H] in
theorem weighted_lower (hc : ∀ i, 1 ≤ q i + c) (x : (multiplier b q).domain)
    {r : ℝ} (hr : r ≤ 0) :
    ‖weighted b q c x‖ ≤ ‖weighted b q c x - (r:ℂ) • (x : H)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine hasSum_le ?_ (parseval b (weighted b q c x)) (parseval b _)
  intro i
  have hp : 0 ≤ q i+c := zero_le_one.trans (hc i)
  have hp' : q i+c ≤ q i+c-r := by linarith
  rw [inner_sub_right,inner_smul_right,weighted_coeff,← sub_mul,← Complex.ofReal_sub,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hp,abs_of_nonneg (hp.trans hp')]
  gcongr

omit [CompleteSpace H] in
theorem weighted_dominates (hc : ∀ i, 1 ≤ q i + c) (x : (multiplier b q).domain) :
    ‖(x : H)‖ ≤ ‖weighted b q c x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine hasSum_le ?_ (parseval b (x : H)) (parseval b _)
  intro i
  rw [weighted_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
    ((hc i).trans (le_abs_self _))) _

omit [CompleteSpace H] in
theorem relative_positive (hc : ∀ i, 1 ≤ q i + c) (hn : ‖B‖ < 1)
    {t : ℝ} {x : H} (hx : x ∈ eigenspace (relativeSum b q c B) t) (hx' : ‖x‖ = 1) :
    0 < t+c := by
  obtain ⟨hx,he⟩ := hx
  let y : (multiplier b q).domain := ⟨x,hx⟩
  let z := weighted b q c y
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by rw [show (y:H) = x from rfl,hx']; norm_num)
    (weighted_dominates hc y)
  by_contra ht
  have hl := weighted_lower hc y (le_of_not_gt ht)
  change ‖z‖ ≤ ‖z - ((t+c : ℝ) : ℂ) • x‖ at hl
  change multiplier b q y + B z = _ at he
  have hu : z - ((t+c : ℝ) : ℂ) • x = -B z := by
    rw [Complex.ofReal_add,add_smul,← he]
    change multiplier b q y + (c:ℂ) • x - _ = _
    abel
  rw [hu,norm_neg] at hl
  exact (mul_lt_of_lt_one_left hp hn).not_ge (hl.trans (B.le_opNorm _))

theorem Balanced.discrete (hb : Balanced b q c B)
    (ha : ∀ R : ℝ, {i | q i ≤ R}.Finite) (hc : ∀ i, 1 ≤ q i + c)
    (hn : ‖B‖ < 1) :
    IsSelfAdjoint (relativeSum b q c B) ∧ Nonempty (DiscreteBasis (relativeSum b q c B)) := by
  obtain ⟨hs,K,h⟩ := hb.compact ha hc hn
  obtain ⟨ι,v,p,he⟩ := h.realBasis
  have hl (i) : 0 < p i+c := relative_positive (b := b) hc hn
    (x := v i) (he i) (v.orthonormal.norm_eq_one i)
  refine ⟨hs,⟨⟨ι,v,p,fun i => (he i).choose,fun i => (he i).choose_spec,fun R => ?_⟩⟩⟩
  refine (h.finite_window v p he (max R c)).subset ?_
  intro i hi
  change |p i| ≤ max R c
  exact abs_le.mpr ⟨by linarith [hl i,le_max_right R c],le_trans hi (le_max_left _ _)⟩

end BerryTabor.Toroidal
