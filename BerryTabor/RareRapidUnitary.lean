module

public import BerryTabor.RareRapidSeparate

@[expose] public section


/-!
# Invariance of local comparison under a Hilbert space identification

Moving the model space through a unitary leaves the unbounded physical
operator unchanged. Domain membership, action on cutoff vectors, norm
estimates and pairwise overlaps are transported together.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Symbol

variable {F G Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : G ≃ₗᵢ[ℂ] F)

def identify : G →L[ℂ] F := e.toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace G] [CompleteSpace F] in
theorem identify_bound : ‖identify e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖e x‖ ≤ _
    rw [e.norm_map,one_mul]

def pulled (Q : Operators F) : Operators G :=
  (identify e.symm).comp (Q.comp (identify e))

omit [CompleteSpace G] [CompleteSpace F] in
theorem pulled_apply (Q : Operators F) (x : G) : pulled e Q x = e.symm (Q (e x)) := rfl

omit [CompleteSpace G] [CompleteSpace F] in
theorem pulled_symm (Q : Operators F) (x : F) : pulled e Q (e.symm x) = e.symm (Q x) := by
  rw [pulled_apply,e.apply_symm_apply]

omit [CompleteSpace G] [CompleteSpace F] [CompleteSpace Y] in
theorem comp_identify_le (u : G →L[ℂ] Y) : ‖u.comp (identify e.symm)‖ ≤ ‖u‖ :=
  (u.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (identify_bound _))

theorem through_bound (R : Operators G) :
    ‖(ContinuousLinearMap.adjoint (identify e.symm)).comp (R.comp (identify e.symm))‖ ≤ ‖R‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (identify_bound _)).trans (comp_identify_le e R)

namespace OperatorMap

variable {P : Y →ₗ.[ℂ] Y} {Q A : Operators F} {B R Z : ℝ}
    (T : OperatorMap P (pulled e Q) (pulled e A) B R Z)

theorem gram_transfer :
    let V := T.U.comp (identify e.symm)
    ‖(ContinuousLinearMap.adjoint A).comp A -
      (ContinuousLinearMap.adjoint (V.comp A)).comp (V.comp A)‖ ≤ Z := by
  have ht := (through_bound e _).trans T.gram
  intro V
  refine (le_of_eq (congrArg norm ?_)).trans ht
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  have he (x : F) : identify e.symm x = e.symm x := rfl
  simp only [V,sub_apply,inner_sub_left,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,he,pulled_symm,e.symm.inner_map_map]

omit [CompleteSpace F] in
theorem egorov_transfer :
    ‖T.L.comp (identify e.symm) - (T.U.comp (identify e.symm)).comp (Q.comp A)‖ ≤ R := by
  refine (le_of_eq (congrArg norm ?_)).trans ((comp_identify_le e _).trans T.egorov)
  apply ContinuousLinearMap.ext
  intro x
  have he (x : F) : identify e.symm x = e.symm x := rfl
  simp only [sub_apply,ContinuousLinearMap.comp_apply,he,pulled_symm]

def transfer : OperatorMap P Q A B R Z where
  U := T.U.comp (identify e.symm)
  L := T.L.comp (identify e.symm)
  bound := (comp_identify_le e _).trans T.bound
  range x := by
    change T.U (e.symm (A x)) ∈ _
    rw [← pulled_symm]
    exact T.range _
  action x := by
    refine Eq.trans ?_ (T.action (e.symm x))
    exact congrArg P.toFun (Subtype.ext (congrArg T.U (pulled_symm e A x).symm))
  gram := gram_transfer e T
  egorov := egorov_transfer e T

end OperatorMap

def pullFamily (Q : Family (Operators F)) : Family (Operators G) :=
  fun h => pulled e (Q h)

def through (U : Family (G →L[ℂ] Y)) : Family (F →L[ℂ] Y) :=
  fun h => (U h).comp (identify e.symm)

theorem MapEstimate.transfer {P : ℝ → Y →ₗ.[ℂ] Y} {Q A : Family (Operators F)}
    {U : Family (G →L[ℂ] Y)} {d : ℕ}
    (h : MapEstimate d P (pullFamily e Q) (pullFamily e A) U) :
    MapEstimate d P Q A (through e U) := by
  obtain ⟨B,R,Z,hB,hR,hZ,ht⟩ := h
  refine ⟨B,R,Z,hB,hR,hZ,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨D,hd⟩ := hs
  exact ⟨D.transfer e,congrArg (fun v => v.comp (identify e.symm)) hd⟩

theorem overlap_transfer {A B : Family (Operators F)}
    {U V : Family (G →L[ℂ] Y)} {K : ℕ}
    (h : Remainder K (Overlap U V (pullFamily e A) (pullFamily e B))) :
    Remainder K (Overlap (through e U) (through e V) A B) := by
  obtain ⟨C,hC,ht⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with t hs
  have hh := (through_bound e _).trans hs
  refine (le_of_eq (congrArg norm ?_)).trans hh
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  have he (x : F) : identify e.symm x = e.symm x := rfl
  simp only [Overlap,through,pullFamily,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,he,pulled_symm]

end BerryTabor.Symbol
