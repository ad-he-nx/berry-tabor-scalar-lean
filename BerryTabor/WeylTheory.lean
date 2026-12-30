module

public import BerryTabor.WeylCalc
public import BerryTabor.MatchingWaveStar

@[expose] public section


/-! # The Weyl commutator and the skew generator as actual bounded operators -/
noncomputable section
namespace BerryTabor.Toroidal
open Symbol Filter Topology
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {θ : ℝ → J → E}
    {a b : Modes J E L} {K : ℕ} {p r : ℕ → Modes J E L}
    {Q W : Family (Op J L)}


omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
lemma quant_neg (θ : ℝ → J → E) (h : ℝ) (ha : Nice a) :
    quant θ h (-a) = -quant θ h a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← quant_add θ h ha.neg ha,neg_add_cancel,quant_zero]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
lemma basic_skew (θ : ℝ → J → E) (m : ℕ) (ha : Nice a) (he : adj a = -a) (h : ℝ) :
    basic θ m a h ∈ skewAdjoint (Op J L) := by
  change star ((h^m) • quant θ h a) = -((h^m) • quant θ h a)
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^m) (quant θ h a),star_smul,
    quant_star θ h ha,he,quant_neg θ h ha]
  simp

variable {H : J → E → ℝ} {freq : J → E → E}

def rules (θ : ℝ → J → E) (K : ℕ)
    (hs : ∀ j, ContDiff ℝ ∞ (H j)) (hfreq : ∀ j, ContDiff ℝ ∞ (freq j))
    (he : ∀ j x k, inner ℝ k (freq j x) = fderiv ℝ (H j) x k) :
    WeylRules (calculus (L := L) θ K) H freq where
  quantize := basic θ
  skew := by
    intro Q hQ hsa m hm δ _ τ _
    have hp := certificate hQ
    have hh := (hp.nice (m+1)).multiplier hfreq δ τ
    have hb := basic_rep θ K m hh
    refine ⟨⟨_,hb⟩,basic_skew θ m hh (adj_multiplier (hp.hermitian hsa _) freq δ τ),?_,?_⟩
    · intro i _ hi
      exact (congrFun hb.coeff_eq i).trans (by simp [mono,ne_of_lt hi])
    · exact (congrFun hb.coeff_eq m).trans (by simp [mono,show m < K by omega])
  leading := by
    intro X Y m hx hy hm hv hp j x k
    have h₁ := certificate hx
    have h₂ := certificate hy
    obtain ⟨s,hS⟩ := h₁.supports
    obtain ⟨t,hT⟩ := h₂.supports
    have hh := (h₁.bracket h₂ (fun i => (hS i).1) (fun i => (hT i).1)).coeff_eq
    have h := (congrFun hh (m+1)).trans
      (comm_first s t (fun i => (calculus θ K).c i Y) hv hm)
    rw [hp,productTerm_comm_principal (hS m).1 (hT 0).2 hs he] at h
    exact congrFun (congrFun (congrFun h j) x) k

end BerryTabor.Toroidal
