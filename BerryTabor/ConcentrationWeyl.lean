module

public import BerryTabor.SpectralBand
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section


/-!
# Band counts under bounded perturbations

Projection of a narrow spectral band into a larger one is injective
when the difference of radii exceeds the perturbation norm. The bound
uses the norm on the entire input span, independently of its dimension.
Only the matrix coefficients of the perturbation between the two bases
are required, so the two diagonal operators can be unbounded.
-/

noncomputable section

namespace BerryTabor.Weyl

open Matching Filter Set Topology
open scoped ComplexConjugate

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : HilbertBasis ι ℂ E} {w : HilbertBasis κ ℂ E}
    {a : ι → ℝ} {b : κ → ℝ} {T : E →L[ℂ] E}

def Perturbs (v : HilbertBasis ι ℂ E) (a : ι → ℝ)
    (w : HilbertBasis κ ℂ E) (b : κ → ℝ) (T : E →L[ℂ] E) : Prop :=
  ∀ i j, inner ℂ (w j) (T (v i)) = ((b j - a i : ℝ) : ℂ) * inner ℂ (w j) (v i)

theorem Perturbs.symm [CompleteSpace E] (h : Perturbs v a w b T) :
    Perturbs w b v a (-ContinuousLinearMap.adjoint T) := by
  intro j i
  rw [neg_apply,inner_neg_right,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, h, map_mul,Complex.conj_ofReal,inner_conj_symm,← neg_mul,
    ← Complex.ofReal_neg,neg_sub]

theorem Perturbs.of_operator [CompleteSpace E] (P : E →ₗ.[ℂ] E) (hP : IsSelfAdjoint P)
    (hv : ∀ i, v i ∈ P.domain) (hw : ∀ j, w j ∈ P.domain)
    (href : ∀ i, P ⟨v i,hv i⟩ = (a i : ℂ) • v i + T (v i))
    (he : ∀ j, P ⟨w j,hw j⟩ = (b j : ℂ) • w j) :
    Perturbs v a w b T := by
  intro i j
  have hh := weak_eigenvector P hP ⟨w j,hw j⟩ ⟨v i,hv i⟩ (he j)
  rw [href,inner_add_right,inner_smul_right] at hh
  rw [Complex.ofReal_sub,sub_mul]
  exact eq_sub_of_add_eq' hh

private theorem synthesis_norm [Fintype ι] {e : ι → E} (he : Orthonormal ℂ e)
    (c : ι → ℂ) : ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),he.inner_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]

private theorem synthesis_bound [Fintype ι] {e : ι → E} (he : Orthonormal ℂ e)
    (c : ι → ℂ) {g : ι → ℝ} {μ r : ℝ} (hr : 0 ≤ r) (hg : ∀ i, |g i - μ| ≤ r) :
    ‖∑ i, (c i * ((g i - μ : ℝ) : ℂ)) • e i‖ ≤ r * ‖∑ i, c i • e i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [synthesis_norm he,mul_pow,synthesis_norm he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hr).mpr (hg i)) (sq_nonneg _)

theorem Perturbs.count (h : Perturbs v a w b T) (s : Finset ι) (t : Finset κ)
    {μ r R : ℝ} (hr : 0 ≤ r) (hR : r + ‖T‖ < R)
    (hs : ∀ i ∈ s, |a i - μ| ≤ r) (ht : ∀ k ∉ t, R ≤ |b k - μ|) :
    s.card ≤ t.card := by
  classical
  let e (i : ↥s) := v i.val
  let z (i : ↥s) (k : ↥t) := inner ℂ (w k.val) (e i)
  have he : Orthonormal ℂ e := v.orthonormal.comp Subtype.val Subtype.val_injective
  suffices hi : LinearIndependent ℂ z by
    simpa only [Module.finrank_pi,Fintype.card_coe] using hi.fintype_card_le_finrank

  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let x := ∑ i, c i • e i
  let y := ∑ i, (c i * ((a i.val - μ : ℝ) : ℂ)) • e i
  have hw : window w t x = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hh := congrFun hc (⟨k,hk⟩ : ↥t)
    change inner ℂ (w k) (∑ i, c i • e i) • _ = _
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,z] at hh
    simp only [inner_sum,inner_smul_right,hh,zero_smul]
  have hd (k) : inner ℂ (w k) (y + T x) =
      ((b k - μ : ℝ) : ℂ) * inner ℂ (w k) x := by
    simp only [x,y,e,inner_add_right,map_sum,map_smul,inner_sum,inner_smul_right,
      Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i.val k]
    simp only [Complex.ofReal_sub]
    ring
  have hp := lt_of_le_of_lt (add_nonneg hr (norm_nonneg T)) hR
  have hh := window_error w (fun k => b k - μ) t x (y + T x) 0 R hp
    (fun k hk => by simpa only [zero_sub,abs_neg] using ht k hk) hd
  rw [hw,sub_zero,Complex.ofReal_zero,zero_smul,sub_zero] at hh
  have hy : ‖y‖ ≤ r * ‖x‖ := synthesis_bound he c
    (g := fun i => a i.val) (μ := μ) hr (fun i => hs _ i.property)
  have he' : R * ‖x‖ ≤ (r + ‖T‖) * ‖x‖ := by
    rw [add_mul]
    exact hh.trans ((norm_add_le _ _).trans (add_le_add hy (T.le_opNorm x)))
  have hz : x = 0 := by
    by_contra hn
    exact (mul_lt_mul_of_pos_right hR (norm_pos_iff.mpr hn)).not_ge he'
  exact Fintype.linearIndependent_iff.mp he.linearIndependent c hz

end BerryTabor.Weyl

