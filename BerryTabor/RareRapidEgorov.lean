module

public import BerryTabor.RareRapidSeparate

@[expose] public section


/-!
# From local Egorov conjugation to a comparison estimate

The hypotheses test the original forward and reverse compositions.
Forward microlocal unitarity is tested on A x. The reverse composition
is needed only on P U A x. The Egorov error is the error in U* P U
against the classical Weyl expansion on A x. No bounded extension of
the physical operator is part of these hypotheses.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Symbol

open ContinuousLinearMap (adjoint)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

structure Conjugation (P : Y →ₗ.[ℂ] Y) (Q A : Operators G)
    (U : G →L[ℂ] Y) (B R Z : ℝ) : Prop where
  bound : ‖U‖ ≤ B
  range : ∀ x, U (A x) ∈ P.domain
  forward : ∀ x, ‖A x - adjoint U (U (A x))‖ ≤ Z * ‖x‖
  reverse : ∀ x, ‖P ⟨_,range x⟩ - U (adjoint U (P ⟨_,range x⟩))‖ ≤ R * ‖x‖
  egorov : ∀ x, ‖adjoint U (P ⟨_,range x⟩) - Q (A x)‖ ≤ R * ‖x‖

namespace Conjugation

variable {P : Y →ₗ.[ℂ] Y} {Q A : Operators G} {U : G →L[ℂ] Y}
    {B R Z : ℝ} (h : Conjugation P Q A U B R Z)

theorem intertwines (x : G) :
    ‖P ⟨_,h.range x⟩ - U (Q (A x))‖ ≤ ((1+B)*R) * ‖x‖ := by
  let y := P ⟨_,h.range x⟩
  let z := Q (A x)
  have he : y - U z = (y - U (adjoint U y)) + U (adjoint U y - z) := by
    rw [map_sub]
    abel
  change ‖y - U z‖ ≤ _
  rw [he,add_mul,one_mul,add_mul,mul_assoc B]
  refine (norm_add_le _ _).trans (add_le_add (h.reverse x) ?_)
  exact (U.le_opNorm _).trans
    (mul_le_mul h.bound (h.egorov x) (norm_nonneg _) ((norm_nonneg _).trans h.bound))

include h in
theorem gram {c : ℝ} (hA : ‖A‖ ≤ c) (hZ : 0 ≤ Z) :
    ‖(adjoint A).comp A - (adjoint (U.comp A)).comp (U.comp A)‖ ≤ c*Z := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ((norm_nonneg _).trans hA) hZ) fun x => ?_
  rw [sub_apply,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← map_sub,mul_assoc]
  refine ((adjoint A).le_opNorm _).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_mul hA (h.forward x) (norm_nonneg _) ((norm_nonneg _).trans hA)

def residual : G →ₗ[ℂ] Y :=
  P.toFun.comp (LinearMap.codRestrict P.domain (U.comp A).toLinearMap h.range) -
    (U.comp (Q.comp A)).toLinearMap

def operatorMap {c : ℝ} (hA : ‖A‖ ≤ c) (hR : 0 ≤ R) (hZ : 0 ≤ Z) :
    OperatorMap P Q A B ((1+B)*R) (c*Z) where
  U := U
  L := h.residual.mkContinuous ((1+B)*R) h.intertwines + U.comp (Q.comp A)
  bound := h.bound
  range := h.range
  action x := by
    change P ⟨_,h.range x⟩ = (P ⟨_,h.range x⟩ - U (Q (A x))) + U (Q (A x))
    rw [sub_add_cancel]
  gram := h.gram hA hZ
  egorov := by
    rw [add_sub_cancel_right]
    have hB := (norm_nonneg _).trans h.bound
    exact h.residual.mkContinuous_norm_le (by positivity) h.intertwines

end Conjugation

def EgorovEstimate (d : ℕ) (P : ℝ → Y →ₗ.[ℂ] Y) (Q A : Family (Operators G))
    (U : Family (G →L[ℂ] Y)) : Prop :=
  ∃ B R Z : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ 0 ≤ Z ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    Conjugation (P h) (Q h) (A h) (U h) B (R*h^(order d)) (Z*h^(d+1))

theorem EgorovEstimate.comparison {d : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y}
    {Q A : Family (Operators G)} {U : Family (G →L[ℂ] Y)}
    (ht : EgorovEstimate d P Q A U) (ha : Remainder 0 A) :
    MapEstimate d P Q A U := by
  obtain ⟨B,R,Z,hB,hR,hZ,hh⟩ := ht
  obtain ⟨C,hC,hc⟩ := ha
  refine ⟨B,(1+B)*R,C*Z,hB,by positivity,by positivity,?_⟩
  filter_upwards [hh,hc,self_mem_nhdsWithin] with h ht hA (hp : 0 < h)
  rw [pow_zero,mul_one] at hA
  rw [mul_assoc (1+B) R,mul_assoc C Z]
  exact ⟨ht.operatorMap hA (by positivity) (by positivity),rfl⟩

end BerryTabor.Symbol
