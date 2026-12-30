module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Matching quasimodes to spectral labels, with multiplicity

Section 4 of the manuscript needs no spacing assumption. The labels of the
eigenbasis distinguish eigenvectors even at an exactly repeated eigenvalue.
Each quasimode is projected to its own spectral window. Parseval bounds the
error, and Cauchy–Schwarz shows that the projected family stays independent.
For every subset these projections belong to the span of the union of its
windows. Comparing dimensions proves the Hall inequalities.

The eigenbasis can be infinite. Only the windows used for matching need to be
finite. We use `w i` for the operator applied to the quasimode `v i`, so the
operator need only be defined on its domain.
-/

noncomputable section

namespace BerryTabor.Matching

open Finset Submodule

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Linear independence inside a given family of finite spans suffices for
distinct representatives. The spanning vectors may themselves be dependent. -/
theorem matching_of_independent_spans [Finite ι] (b : κ → E) (t : ι → Finset κ)
    {z : ι → E} (hi : LinearIndependent ℂ z)
    (hs : ∀ i, z i ∈ span ℂ (Set.range (fun k : ↥(t i) => b k.val))) :
    ∃ m : ι ↪ κ, ∀ i, m i ∈ t i := by
  classical
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    let Z : ↥s → E := fun i => z i.val
    let B : ↥(s.biUnion t) → E := fun k => b k.val
    have : Module.Finite ℂ (span ℂ (Set.range B)) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range B)
    have hZ : LinearIndependent ℂ Z := hi.comp Subtype.val Subtype.val_injective
    have hsub : span ℂ (Set.range Z) ≤ span ℂ (Set.range B) := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hinc : Set.range (fun k : ↥(t i.val) => b k.val) ⊆ Set.range B := by
        rintro _ ⟨k, rfl⟩
        exact ⟨⟨k.val, mem_biUnion.mpr ⟨i.val, i.property, k.property⟩⟩, rfl⟩
      exact span_mono hinc (hs i.val)
    calc
      s.card = Fintype.card ↥s := (Fintype.card_coe s).symm
      _ = Module.finrank ℂ (span ℂ (Set.range Z)) := (finrank_span_eq_card hZ).symm
      _ ≤ Module.finrank ℂ (span ℂ (Set.range B)) := Submodule.finrank_mono hsub
      _ ≤ Fintype.card ↥(s.biUnion t) := finrank_range_le_card B
      _ = (s.biUnion t).card := Fintype.card_coe _
  obtain ⟨m, hm, hm'⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨⟨m, hm⟩, hm'⟩

/-- The norm of the synthesis error is bounded by the square root of the
number of labels times the per-vector bound. We keep the radius multiplied
throughout to avoid a division. -/
theorem independent_of_small_errors [Fintype ι] {v z : ι → E} {radius err lower : ℝ}
    (hr : 0 < radius)
    (hsmall : Real.sqrt (Fintype.card ι : ℝ) * err < lower * radius)
    (hframe : ∀ c : ι → ℂ, lower * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ ‖∑ i, c i • v i‖)
    (herror : ∀ i, radius * ‖v i - z i‖ ≤ err) :
    LinearIndependent ℂ z := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  have he : 0 ≤ err := (mul_nonneg hr.le (norm_nonneg _)).trans (herror j)
  let length := Real.sqrt (∑ i, ‖c i‖ ^ 2)
  have hlen : 0 < length := by
    apply Real.sqrt_pos.mpr
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨j, mem_univ j, pow_pos (norm_pos_iff.mpr hj) 2⟩
  have hcs : ∑ i, ‖c i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * length := by
    simpa [length] using
      Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ι => (1 : ℝ)) (fun i => ‖c i‖)
  have hdiff : ∑ i, c i • (v i - z i) = ∑ i, c i • v i := by
    simp only [smul_sub, sum_sub_distrib, hc, sub_zero]
  apply (not_le_of_gt (mul_lt_mul_of_pos_right hsmall hlen))
  calc
    lower * radius * length = radius * (lower * length) := by ring
    _ ≤ radius * ‖∑ i, c i • v i‖ := mul_le_mul_of_nonneg_left (hframe c) hr.le
    _ = radius * ‖∑ i, c i • (v i - z i)‖ := by rw [hdiff]
    _ ≤ radius * ∑ i, ‖c i • (v i - z i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr.le
    _ ≤ ∑ i, ‖c i‖ * err := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (herror i) (norm_nonneg _)
    _ = (∑ i, ‖c i‖) * err := (sum_mul _ _ _).symm
    _ ≤ (Real.sqrt (Fintype.card ι : ℝ) * length) * err :=
      mul_le_mul_of_nonneg_right hcs he
    _ = Real.sqrt (Fintype.card ι : ℝ) * err * length := by ring

/-- Parseval in squared real norms, including an infinite orthonormal basis. -/
theorem parseval (b : HilbertBasis κ ℂ E) (x : E) :
    HasSum (fun k => ‖inner ℂ (b k) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [HilbertBasis.repr_apply_apply, Real.rpow_two] using
    lp.hasSum_norm (by simp : 0 < (2 : ENNReal).toReal) (b.repr x)

/-- Projection onto a finite set of eigenvector labels. -/
def window (b : HilbertBasis κ ℂ E) (t : Finset κ) (x : E) : E :=
  ∑ k ∈ t, inner ℂ (b k) x • b k

theorem window_mem (b : HilbertBasis κ ℂ E) (t : Finset κ) (x : E) :
    window b t x ∈ span ℂ (Set.range (fun k : ↥t => b k.val)) := by
  apply Submodule.sum_mem
  intro k hk
  exact Submodule.smul_mem _ _ (subset_span ⟨⟨k, hk⟩, rfl⟩)

theorem window_coeff [DecidableEq κ] (b : HilbertBasis κ ℂ E) (t : Finset κ)
    (x : E) (k : κ) :
    inner ℂ (b k) (window b t x) = if k ∈ t then inner ℂ (b k) x else 0 := by
  unfold window
  rw [inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite]

/-- Spectral estimate on the discarded component. The weak eigenvalue
identity is needed only for the pair `(v,w)`, with `w = P v`. -/
theorem window_error (b : HilbertBasis κ ℂ E) (actual : κ → ℝ)
    (t : Finset κ) (v w : E) (μ radius : ℝ) (hr : 0 < radius)
    (houtside : ∀ k, k ∉ t → radius ≤ |μ - actual k|)
    (hdiag : ∀ k, inner ℂ (b k) w = (actual k : ℂ) * inner ℂ (b k) v) :
    radius * ‖v - window b t v‖ ≤ ‖w - (μ : ℂ) • v‖ := by
  classical
  apply (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow]
  refine hasSum_le ?_ ((parseval b (v - window b t v)).mul_left (radius ^ 2))
    (parseval b (w - (μ : ℂ) • v))
  intro k
  simp only [inner_sub_right, window_coeff, inner_smul_right, hdiag]
  by_cases hk : k ∈ t
  · simp [hk]
  · rw [ite_eq_right hk, sub_zero, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (actual k) μ, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hr.le (abs_nonneg _)).mpr (houtside k hk)) (sq_nonneg _)

/-- Spectral matching on a possibly infinite eigenbasis with finite windows.
The map is injective on *labels*, allowing repeated model and actual levels. -/
theorem matching_of_quasimodes_locally_finite [Fintype ι] (model : ι → ℝ)
    (actual : κ → ℝ) (b : HilbertBasis κ ℂ E) (v w : ι → E)
    {radius err lower : ℝ} (hr : 0 < radius)
    (hsmall : Real.sqrt (Fintype.card ι : ℝ) * err < lower * radius)
    (hframe : ∀ c : ι → ℂ, lower * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ ‖∑ i, c i • v i‖)
    (hdiag : ∀ i k, inner ℂ (b k) (w i) = (actual k : ℂ) * inner ℂ (b k) (v i))
    (hres : ∀ i, ‖w i - (model i : ℂ) • v i‖ ≤ err)
    (hfinite : ∀ i, {k | |model i - actual k| ≤ radius}.Finite) :
    ∃ m : ι ↪ κ, ∀ i, |model i - actual (m i)| ≤ radius := by
  classical
  let t (i : ι) := (hfinite i).toFinset
  have ht (i : ι) (k : κ) : k ∈ t i ↔ |model i - actual k| ≤ radius :=
    Set.Finite.mem_toFinset _
  let z (i : ι) := window b (t i) (v i)
  have herr (i : ι) : radius * ‖v i - z i‖ ≤ err := by
    have hout : ∀ k, k ∉ t i → radius ≤ |model i - actual k| := by
      intro k hk
      exact (lt_of_not_ge (fun h => hk ((ht i k).mpr h))).le
    exact (window_error b actual (t i) (v i) (w i) (model i) radius hr hout
      (hdiag i)).trans (hres i)
  have hi := independent_of_small_errors hr hsmall hframe herr
  obtain ⟨m, hm⟩ := matching_of_independent_spans b t hi (fun i => window_mem b (t i) (v i))
  exact ⟨m, fun i => (ht i (m i)).mp (hm i)⟩

/-- Finite-spectrum specialization of the preceding theorem. -/
theorem matching_of_quasimodes [Fintype ι] [Fintype κ] (model : ι → ℝ)
    (actual : κ → ℝ) (b : HilbertBasis κ ℂ E) (v w : ι → E)
    {radius err lower : ℝ} (hr : 0 < radius)
    (hsmall : Real.sqrt (Fintype.card ι : ℝ) * err < lower * radius)
    (hframe : ∀ c : ι → ℂ, lower * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ ‖∑ i, c i • v i‖)
    (hdiag : ∀ i k, inner ℂ (b k) (w i) = (actual k : ℂ) * inner ℂ (b k) (v i))
    (hres : ∀ i, ‖w i - (model i : ℂ) • v i‖ ≤ err) :
    ∃ m : ι ↪ κ, ∀ i, |model i - actual (m i)| ≤ radius :=
  matching_of_quasimodes_locally_finite model actual b v w hr hsmall hframe hdiag hres
    (fun _ => Set.toFinite _)

end BerryTabor.Matching
