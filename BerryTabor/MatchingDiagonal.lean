module

public import BerryTabor.MatchingOperator

@[expose] public section


/-!
# Real Fourier multipliers as unbounded self-adjoint operators

For any complete orthonormal basis and arbitrary real levels, the maximal
weak coefficient domain gives a self-adjoint operator. Finite level fibers
describe the full eigenspaces, including multiplicity. There is no bounded
operator or simple spectrum hypothesis.
-/

noncomputable section

namespace BerryTabor.Matching

open Set Submodule

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis κ ℂ E) (a : κ → ℝ)

theorem coeff_ext {x y : E} (h : ∀ k, inner ℂ (b k) x = inner ℂ (b k) y) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext k
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

/-- Domain on which the coordinate multiplier has a value in the Hilbert space. -/
def multiplierDomain : Submodule ℂ E where
  carrier := {x | ∃ y : E, ∀ k, inner ℂ (b k) y = (a k : ℂ) * inner ℂ (b k) x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x z ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, fun k => by rw [inner_add_right, inner_add_right, hu, hv, mul_add]⟩
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    exact ⟨c • u, fun k => by rw [inner_smul_right, inner_smul_right, hu, mul_left_comm]⟩

def imageValue (x : multiplierDomain b a) : E := x.property.choose

private theorem imageValue_coeff (x : multiplierDomain b a) (k : κ) :
    inner ℂ (b k) (imageValue b a x) = (a k : ℂ) * inner ℂ (b k) (x : E) :=
  x.property.choose_spec k

/-- The diagonal operator on the maximal domain. -/
def multiplier : E →ₗ.[ℂ] E where
  domain := multiplierDomain b a
  toFun := {
    toFun := imageValue b a
    map_add' := by
      intro x y
      apply coeff_ext b
      intro k
      simp only [imageValue_coeff, coe_add, inner_add_right, mul_add]
    map_smul' := by
      intro c x
      apply coeff_ext b
      intro k
      simp only [RingHom.id_apply, imageValue_coeff, coe_smul_of_tower, inner_smul_right,
        mul_left_comm]
  }

theorem multiplier_coeff (x : (multiplier b a).domain) (k : κ) :
    inner ℂ (b k) (multiplier b a x) = (a k : ℂ) * inner ℂ (b k) (x : E) :=
  imageValue_coeff b a x k

theorem multiplier_dom (k : κ) : b k ∈ (multiplier b a).domain := by
  classical
  refine ⟨(a k : ℂ) • b k, ?_⟩
  intro i
  rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  by_cases he : i = k <;> simp [he]

theorem multiplier_eigen (k : κ) :
    multiplier b a ⟨b k, multiplier_dom b a k⟩ = (a k : ℂ) • b k := by
  classical
  apply coeff_ext b
  intro i
  rw [multiplier_coeff, inner_smul_right]
  change (a i : ℂ) * inner ℂ (b i) (b k) = _
  rw [orthonormal_iff_ite.mp b.orthonormal]
  by_cases he : i = k <;> simp [he]

theorem multiplier_dense : Dense ((multiplier b a).domain : Set E) := by
  have hs : span ℂ (range b) ≤ (multiplier b a).domain := by
    apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact multiplier_dom b a k
  apply Dense.mono (show (span ℂ (range b) : Set E) ⊆ _ from hs)
  intro x
  change x ∈ (span ℂ (range b)).topologicalClosure
  rw [b.dense_span]
  exact mem_top

theorem multiplier_symmetric : (multiplier b a).IsFormalAdjoint (multiplier b a) := by
  intro x y
  rw [← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner (x : E)]
  apply tsum_congr
  intro i
  rw [← inner_conj_symm (multiplier b a x) (b i), multiplier_coeff, map_mul,
    Complex.conj_ofReal, inner_conj_symm, multiplier_coeff]
  ring

variable [CompleteSpace E]

/-- Testing the adjoint on all basis vectors forces membership in the maximal
domain. This is what upgrades formal symmetry to self-adjointness. -/
theorem multiplier_selfAdjoint : IsSelfAdjoint (multiplier b a) := by
  let P := multiplier b a
  have hd : Dense (P.domain : Set E) := multiplier_dense b a
  have hf : P.IsFormalAdjoint P.adjoint := (LinearPMap.adjoint_isFormalAdjoint hd).symm
  have hc (x : P.adjoint.domain) (k : κ) :
      inner ℂ (b k) (P.adjoint x) = (a k : ℂ) * inner ℂ (b k) (x : E) := by
    have h := hf ⟨b k, multiplier_dom b a k⟩ x
    change inner ℂ (multiplier b a _) _ = _ at h
    rw [multiplier_eigen, inner_smul_left, Complex.conj_ofReal] at h
    exact h.symm
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm _ ((multiplier_symmetric b a).le_adjoint hd)
  refine ⟨fun x hx => ⟨P.adjoint ⟨x, hx⟩, hc _⟩, ?_⟩
  intro x y hxy
  apply coeff_ext b
  intro k
  rw [hc, multiplier_coeff, hxy]

section Eigenspace

/-- Eigenspace in the ambient Hilbert space, with domain membership explicit. -/
def eigenspace (P : E →ₗ.[ℂ] E) (r : ℝ) : Submodule ℂ E where
  carrier := {x | ∃ hx : x ∈ P.domain, P ⟨x, hx⟩ = (r : ℂ) • x}
  zero_mem' := ⟨P.domain.zero_mem, by
    change P 0 = (r : ℂ) • (0 : E)
    simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨P.domain.add_mem hx hy, ?_⟩
    change P (⟨x, hx⟩ + ⟨y, hy⟩) = _
    rw [LinearPMap.map_add, hx', hy', smul_add]
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨P.domain.smul_mem c hx, ?_⟩
    change P (c • ⟨x, hx⟩) = _
    rw [LinearPMap.map_smul, hx', smul_comm]

/-- Every eigenfunction at a level with a finite fiber is a finite linear
combination of exactly the modes at that level. -/
theorem eigenspace_eq_span (P : E →ₗ.[ℂ] E) (hP : IsSelfAdjoint P)
    (dom : ∀ k, b k ∈ P.domain) (he : ∀ k, P ⟨b k, dom k⟩ = (a k : ℂ) • b k)
    (r : ℝ) (t : Finset κ) (ht : ∀ k, k ∈ t ↔ a k = r) :
    eigenspace P r = span ℂ (range (fun k : ↥t => b k.val)) := by
  classical
  apply le_antisymm
  · rintro x ⟨hx, hx'⟩
    have hw : x = window b t x := by
      apply coeff_ext b
      intro k
      rw [window_coeff]
      split_ifs with hk
      · rfl
      have h := weak_eigenvector P hP ⟨b k, dom k⟩ ⟨x, hx⟩ (he k)
      rw [hx', inner_smul_right] at h
      have hne : (r : ℂ) ≠ (a k : ℂ) := by
        intro heq
        exact hk ((ht k).mpr (Complex.ofReal_injective heq.symm))
      exact (mul_eq_mul_right_iff.mp h).resolve_left hne
    rw [hw]
    exact window_mem b t x
  · apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨dom k.val, by rw [he, (ht _).mp k.property]⟩

/-- The cardinality of a finite label fiber counts spectral multiplicity. -/
theorem eigenspace_finrank (P : E →ₗ.[ℂ] E) (hP : IsSelfAdjoint P)
    (dom : ∀ k, b k ∈ P.domain) (he : ∀ k, P ⟨b k, dom k⟩ = (a k : ℂ) • b k)
    (r : ℝ) (t : Finset κ) (ht : ∀ k, k ∈ t ↔ a k = r) :
    Module.finrank ℂ (eigenspace P r) = t.card := by
  rw [eigenspace_eq_span b a P hP dom he r t ht]
  exact (finrank_span_eq_card
    (b.orthonormal.linearIndependent.comp (fun k : ↥t => k.val) Subtype.val_injective)).trans
      (Fintype.card_coe t)

theorem multiplier_finrank (r : ℝ) (t : Finset κ) (ht : ∀ k, k ∈ t ↔ a k = r) :
    Module.finrank ℂ (eigenspace (multiplier b a) r) = t.card :=
  eigenspace_finrank b a _ (multiplier_selfAdjoint b a) (multiplier_dom b a)
    (multiplier_eigen b a) r t ht

end Eigenspace

end BerryTabor.Matching
