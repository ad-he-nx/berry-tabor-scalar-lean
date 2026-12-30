module

public import BerryTabor.RareRapidHilbert

@[expose] public section


/-!
# Assembling local intertwining maps

Individual maps from the local model spaces can be added if the
pairwise overlaps of their cutoff images are small. The only sums in
the norm losses are over the fixed finite chart set. In particular
this step does not depend on the number of quantum levels.
-/

open Filter Topology
open scoped Classical

noncomputable section

namespace BerryTabor.Symbol

variable {J : Type} [Fintype J]
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

namespace OperatorMap

variable {P : Y →ₗ.[ℂ] Y} {Q A : Operators F} {q a : J → Operators G}
    {B R Z : ℝ} (D : ∀ i, OperatorMap P (q i) (a i) B R Z)
    (f : J → F →L[ℂ] G) (hf : ∀ i, ‖f i‖ ≤ 1) (hi : ∀ x y, ∑ i, inner ℂ (f i x) (f i y) = inner ℂ x y)
    (hq : ∀ i x, f i (Q x) = q i (f i x)) (ha : ∀ i x, f i (A x) = a i (f i x))
    (cross : ∀ i j, i ≠ j →
      ‖(ContinuousLinearMap.adjoint ((D i).U.comp (a i))).comp ((D j).U.comp (a j))‖ ≤ Z)

private def err (i j : J) : Operators G :=
  (if i = j then (ContinuousLinearMap.adjoint (a j)).comp (a i) else 0) -
    (ContinuousLinearMap.adjoint ((D j).U.comp (a j))).comp ((D i).U.comp (a i))

omit [Fintype J] in
include cross in
private theorem err_le (i j : J) : ‖err D i j‖ ≤ Z := by
  by_cases h : i = j
  · subst j
    simpa [err] using (D i).gram
  · simpa [err,h] using cross j i (Ne.symm h)

include hi ha in
private theorem gram_err :
    let U := ∑ i, (D i).U.comp (f i)
    (ContinuousLinearMap.adjoint A).comp A -
      (ContinuousLinearMap.adjoint (U.comp A)).comp (U.comp A) =
      ∑ i, ∑ j, (ContinuousLinearMap.adjoint (f j)).comp ((err D i j).comp (f i)) := by
  intro U
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  have he (i j : J) :
      inner ℂ (err D i j (f i x)) (f j y) =
        (if i = j then inner ℂ (a i (f i x)) (a j (f j y)) else 0) -
        inner ℂ ((D i).U (a i (f i x))) ((D j).U (a j (f j y))) := by
    by_cases h : i = j <;> simp [err,h,inner_sub_left,ContinuousLinearMap.adjoint_inner_left]
  simp only [U,sub_apply,inner_sub_left,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,sum_apply,sum_inner,inner_sum,he,
    Finset.sum_sub_distrib,Fintype.sum_ite_eq,← ha]
  rw [hi,Finset.sum_comm]

private theorem sum_bound {W : Type} [NormedAddCommGroup W] (v : J → W)
    (hv : ∀ j, ‖v j‖ ≤ B) :
    ‖∑ j, v j‖ ≤ (Fintype.card J : ℝ) * B := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hv j)

omit [CompleteSpace Y] [CompleteSpace F] [CompleteSpace G] in
include hf in
private theorem comp_bound (v : J → G →L[ℂ] Y) (hv : ∀ i, ‖v i‖ ≤ B) :
    ‖∑ i, (v i).comp (f i)‖ ≤ (Fintype.card J : ℝ) * B := by
  refine sum_bound _ fun i => ((v i).opNorm_comp_le (f i)).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf i)).trans (hv i)

include hf hi ha cross in
private theorem gram_bound :
    let U := ∑ i, (D i).U.comp (f i)
    ‖(ContinuousLinearMap.adjoint A).comp A -
      (ContinuousLinearMap.adjoint (U.comp A)).comp (U.comp A)‖ ≤
      (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) * Z) := by
  dsimp only
  rw [gram_err D f hi ha]
  refine sum_bound _ fun i => sum_bound _ fun j => ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hf j)).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hf i)).trans (err_le D cross i j))

include hf hi hq ha cross in
theorem merge : Nonempty (OperatorMap P Q A ((Fintype.card J : ℝ)*B)
    ((Fintype.card J : ℝ)*R) ((Fintype.card J : ℝ)*((Fintype.card J : ℝ)*Z))) := by
  let U := ∑ i, (D i).U.comp (f i)
  let L := ∑ i, (D i).L.comp (f i)
  have hr (x : F) : U (A x) ∈ P.domain := by
    simp only [U,sum_apply,ContinuousLinearMap.comp_apply,ha]
    exact P.domain.sum_mem fun i _ => (D i).range (f i x)
  refine ⟨U,L,comp_bound f hf (fun i => (D i).U) (fun i => (D i).bound),hr,
    ?_,gram_bound D f hf hi ha cross,?_⟩
  · intro x
    let y (i : J) : P.domain := ⟨_,(D i).range (f i x)⟩
    have hy : (⟨U (A x),hr x⟩ : P.domain) = ∑ i, y i := by
      apply Subtype.ext
      simp only [U,sum_apply,ContinuousLinearMap.comp_apply,ha,Submodule.coe_sum,y]
    change P.toFun _ = _
    rw [hy,map_sum]
    simp only [L,sum_apply,ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun i _ => (D i).action (f i x)
  · have he : L - U.comp (Q.comp A) =
        ∑ i, ((D i).L - (D i).U.comp ((q i).comp (a i))).comp (f i) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [L,U,sub_apply,sum_apply,ContinuousLinearMap.comp_apply,hq,ha,Finset.sum_sub_distrib]
    rw [he]
    exact comp_bound f hf _ (fun i => (D i).egorov)

end OperatorMap

def LocalOperators (d : ℕ) (P : ℝ → Y →ₗ.[ℂ] Y)
    (q a : J → Family (Operators G)) : Prop :=
  ∃ B R Z : ℝ, 0 ≤ B ∧ 0 ≤ Z ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ D : ∀ i, OperatorMap (P h) (q i h) (a i h) B (R*h^(order d)) (Z*h^(d+1)),
      ∀ i j, i ≠ j →
        ‖(ContinuousLinearMap.adjoint ((D i).U.comp (a i h))).comp
          ((D j).U.comp (a j h))‖ ≤ Z*h^(d+1)

theorem LocalOperators.merge {d : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y}
    {Q A : Family (Operators F)} {q a : J → Family (Operators G)}
    (ht : LocalOperators d P q a)
    (f : J → F →L[ℂ] G) (hf : ∀ i, ‖f i‖ ≤ 1) (hi : ∀ x y, ∑ i, inner ℂ (f i x) (f i y) = inner ℂ x y)
    (hq : ∀ i h x, f i (Q h x) = q i h (f i x)) (ha : ∀ i h x, f i (A h x) = a i h (f i x)) :
    OperatorEstimate d P Q A := by
  obtain ⟨B,R,Z,hB,hZ,hh⟩ := ht
  let c : ℝ := Fintype.card J
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c*B,c*R,c*(c*Z),by positivity,by positivity,?_⟩
  filter_upwards [hh] with h ht
  obtain ⟨D,hcross⟩ := ht
  rw [mul_assoc c R,mul_assoc c (c*Z),mul_assoc c Z]
  exact OperatorMap.merge D f hf hi (fun i => hq i h) (fun i => ha i h) hcross

end BerryTabor.Symbol
