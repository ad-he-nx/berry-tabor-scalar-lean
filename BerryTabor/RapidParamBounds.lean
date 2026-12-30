module

public import BerryTabor.RareRapid
public import BerryTabor.ConcentrationFamily

@[expose] public section


/-! # Local polynomial loss in the homological equation with parameters -/
noncomputable section
namespace BerryTabor.Toroidal.RapidModes
open Filter Set Topology
open scoped ContDiff

variable {X Z I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Z]
open Symbol Homological

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E}

def param (g : Z → X → E) (δ : ℝ) (τ : ℕ) (k : L) (z : Z) (x : X) :=
  ‖k‖^τ/δ * reciprocal (‖k‖^τ/δ * inner ℝ (k:E) (g z x))

theorem jets_bound {g : Z → X → E} (hs : Cube.Family g) (n : ℕ) (p : Z × X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in 𝓝 p, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (g q.1) q.2‖ ≤ B := by
  obtain ⟨B,hB⟩ := Finite.exists_le fun i : Fin (n+1) =>
    ‖iteratedFDeriv ℝ i.val (g p.1) p.2‖
  refine ⟨max 0 (B+1),le_max_left _ _,?_⟩
  have he : ∀ᶠ q in 𝓝 p, ∀ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val (g q.1) q.2‖ < B+1 := by
    rw [eventually_all]
    exact fun i => (hs.joint i.val).norm.continuousAt.eventually
      (gt_mem_nhds ((hB i).trans_lt (lt_add_one _)))
  filter_upwards [he] with q hq
  exact fun i hi => (hq ⟨i,by omega⟩).le.trans (le_max_right _ _)

theorem param_bound {g : Z → X → E} (hs : Cube.Family g)
    (δ : ℝ) (τ n : ℕ) (p : Z × X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 p, ∀ k : L,
      ‖iteratedFDeriv ℝ n (param g δ τ k q.1) q.2‖ ≤ C * (1+‖k‖)^(τ+(τ+1)*n) := by
  obtain ⟨B,hB,hb⟩ := jets_bound hs n p
  obtain ⟨A,hA,ha⟩ := reciprocal_uniform n
  let b := |δ⁻¹|
  let c := 1 + b*B
  refine ⟨b * (↑n.factorial * A * c^n), by positivity, ?_⟩
  filter_upwards [hb] with point hpoint
  intro k
  let x := point.2
  let w := 1+‖k‖
  let q := ‖k‖^τ/δ
  let T : E →L[ℝ] ℝ := q • innerSL ℝ (k:E)
  let S : ℝ →L[ℝ] ℝ := q • ContinuousLinearMap.id ℝ ℝ
  have hq : ‖q‖ ≤ b*w^τ := by
    unfold q b w
    rw [Real.norm_eq_abs, div_eq_mul_inv,abs_mul,abs_of_nonneg
      (pow_nonneg (norm_nonneg k) τ), mul_comm]
    gcongr
    linarith
  have hT : ‖T‖ ≤ b*w^(τ+1) := by
    have hi := ((innerSL ℝ (E:=E)).le_opNorm (k:E)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))
    unfold T
    rw [norm_smul,pow_succ,←mul_assoc]
    exact mul_le_mul hq (hi.trans (by change ‖k‖≤1+‖k‖; linarith)) (norm_nonneg _) (by positivity)
  have hS : ‖S‖ ≤ b*w^τ := by
    unfold S
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hq
  have hw : 1≤w := le_add_of_nonneg_right (norm_nonneg _)
  have hD : 1 ≤ c*w^(τ+1) := one_le_mul_of_one_le_of_one_le
    (by unfold c; exact le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hw)
  have hinner : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (T ∘ g point.1) x‖ ≤ (c*w^(τ+1))^i := by
    intro i hi hin
    apply (T.norm_iteratedFDeriv_comp_left (hs.smooth point.1).contDiffAt (by simp : (i : ℕ∞ω) ≤ ∞)).trans
    refine (mul_le_mul hT (hpoint i hin) (norm_nonneg _) (by positivity)).trans ?_
    apply le_trans _ (le_self_pow₀ hD (by omega))
    unfold c
    nlinarith [pow_nonneg (by positivity : 0≤ w) (τ+1)]
  have ht := norm_iteratedFDeriv_comp_le reciprocal_smooth (T.contDiff.comp (hs.smooth point.1))
    (by simp : (n:ℕ∞ω) ≤ ∞) x (fun i hi => ha i hi _) hinner
  change ‖iteratedFDeriv ℝ n (S ∘ (reciprocal ∘ (T ∘ g point.1))) x‖ ≤ _
  apply (S.norm_iteratedFDeriv_comp_left (reciprocal_smooth.comp
    (T.contDiff.comp (hs.smooth point.1))).contDiffAt (by simp : (n:ℕ∞ω) ≤ ∞)).trans
  refine (mul_le_mul hS ht (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,← pow_mul,pow_add]
  unfold w
  ring

end BerryTabor.Toroidal.RapidModes
