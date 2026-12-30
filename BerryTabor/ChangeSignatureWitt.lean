module

public import BerryTabor.MaslovSylvester

@[expose] public section


/-!
# Orthogonal halves with an arbitrary common radical

A nonsingular quadratic form on a space of dimension twice n can be
tested on two orthogonal n-planes. Even when the planes intersect,
the signatures of the two restrictions add up to the total signature.
We prove this from dimension bounds, without choosing complements
or bases in the common radical.
-/

noncomputable section
namespace BerryTabor.Canonical.Transport.Inertia
open QuadraticMap Module Set

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module ℝ V] [Module ℝ W]

def index (A : QuadraticForm ℝ V) : ℝ := (sigPos A : ℝ) - sigNeg A

theorem index_neg (A : QuadraticForm ℝ V) : index (-A) = -index A := by
  rw [index,index,sigNeg_neg,sigPos_neg,neg_sub]

theorem index_equiv {A : QuadraticForm ℝ V} {B : QuadraticForm ℝ W}
    (h : Equivalent A B) : index A = index B := by
  rw [index,index,h.sigPos_eq,h.sigNeg_eq]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

private theorem nonpos_space (A : QuadraticForm ℝ V) :
    ∃ U : Submodule ℝ V, sigPos A + finrank ℝ U = finrank ℝ V ∧
      ∀ x ∈ U, A x ≤ 0 := by
  classical
  let : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨w,he⟩ := A.equivalent_weightedSumSquares
  have hp := he.sigPos_eq
  obtain ⟨e⟩ := he
  let I := {i | 0 < w i}
  let U := Pi.spanSubset ℝ Iᶜ
  refine ⟨U.map e.symm.toLinearEquiv.toLinearMap,?_,?_⟩
  · rw [e.symm.toLinearEquiv.finrank_map_eq,hp,QuadraticForm.sigPos_weightedSumSquares]
    change I.ncard + finrank ℝ (Pi.spanSubset ℝ Iᶜ) = finrank ℝ V
    rw [Pi.dim_spanSubset,Set.ncard_add_ncard_compl,Nat.card_fin]
  · rintro _ ⟨x,hx,rfl⟩
    change A (e.symm x) ≤ 0
    rw [e.symm.map_app,weightedSumSquares_apply]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i ∈ I
    · simp [Pi.mem_spanSubset_iff.mp hx i (by simpa using hi : i ∉ Iᶜ)]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (mul_self_nonneg _)

private theorem bound {H : QuadraticForm ℝ W} {A B : QuadraticForm ℝ V}
    {L R : V →ₗ[ℝ] W} (hl : Function.Injective L)
    (h : ∀ x y, H (L x + R y) = A x + B y) :
    sigPos H + finrank ℝ V + sigNeg B ≤ finrank ℝ W + sigPos A := by
  obtain ⟨X,hX,hx⟩ := nonpos_space A
  obtain ⟨Y,hY,hy⟩ := exists_finrank_eq_sigNeg_and_negDef B
  let F := (L.comp X.subtype).coprod (R.comp Y.subtype)
  have he (z : X × Y) : H (F z) = A z.1.val + B z.2.val := h _ _
  have hb (y : Y) (hn : y ≠ 0) : B y.val < 0 := neg_pos.mp (hy y hn)
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hu := he z
    rw [hz,map_zero] at hu
    have hm := hx _ z.1.property
    have hv : z.2 = 0 := by_contra fun hh => by linarith [hb z.2 hh]
    have hn : L z.1.val = 0 := by
      change L z.1.val + R z.2.val = 0 at hz
      simpa [hv] using hz
    exact Prod.ext (Subtype.ext (hl (hn.trans (map_zero L).symm))) hv
  have hs : ∀ z ∈ F.range, H z ≤ 0 := by
    rintro _ ⟨z,rfl⟩
    rw [he]
    apply add_nonpos (hx _ z.1.property)
    by_cases hz : z.2 = 0
    · simp [hz]
    exact (hb _ hz).le
  have hu := QuadraticForm.sigPos_add_finrank_le_of_nonpos hs
  rw [LinearMap.finrank_range_of_inj hi,finrank_prod] at hu
  omega

theorem halves {H : QuadraticForm ℝ W} {A B : QuadraticForm ℝ V}
    {L R : V →ₗ[ℝ] W} (hl : Function.Injective L) (hr : Function.Injective R)
    (hd : finrank ℝ W = finrank ℝ V + finrank ℝ V)
    (hf : sigPos H + sigNeg H = finrank ℝ W)
    (h : ∀ x y, H (L x + R y) = A x + B y) :
    index H = index A + index B := by
  have h' (x y) : H (R x + L y) = B x + A y := by rw [add_comm,h,add_comm]
  have h₁ := bound hl h
  have h₂ := bound hr h'
  have h₃ := bound (H := -H) (A := -A) (B := -B) (R := R) hl
    (fun x y => by simp only [neg_apply,h,neg_add])
  have h₄ := bound (H := -H) (A := -B) (B := -A) (R := L) hr
    (fun x y => by simp only [neg_apply,h',neg_add])
  simp only [sigPos_neg,sigNeg_neg] at h₃ h₄
  have he : sigPos H + sigNeg A + sigNeg B = sigNeg H + sigPos A + sigPos B := by omega
  have he' := congrArg (fun n : ℕ => (n : ℝ)) he
  simp only [Nat.cast_add] at he'
  unfold index
  linarith

end BerryTabor.Canonical.Transport.Inertia
