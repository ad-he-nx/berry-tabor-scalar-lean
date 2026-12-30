module

public import BerryTabor.RareRapidPhysical
public import BerryTabor.RareRapidBands

@[expose] public section


/-!
# Comparison directly on the Hilbert space of a physical operator

The physical operator may be unbounded. The input consists of bounded
operators U and L, where L is the action of the physical operator on
the range of U after the cutoff. The Gram and intertwining estimates
are operator norm estimates. There is no choice of spectral labels in
this input.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Classical

noncomputable section

namespace BerryTabor

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace Symbol
open Toroidal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

structure OperatorMap (P : Y →ₗ.[ℂ] Y) (Q A : Operators F) (B R Z : ℝ) where
  U : F →L[ℂ] Y
  L : F →L[ℂ] Y
  bound : ‖U‖ ≤ B
  range : ∀ x, U (A x) ∈ P.domain
  action : ∀ x, P ⟨_,range x⟩ = L x
  gram : ‖(ContinuousLinearMap.adjoint A).comp A -
    (ContinuousLinearMap.adjoint (U.comp A)).comp (U.comp A)‖ ≤ Z
  egorov : ‖L - U.comp (Q.comp A)‖ ≤ R

namespace OperatorMap

variable {P : Y →ₗ.[ℂ] Y} {Q A : Operators F} {B R Z : ℝ}
    (T : OperatorMap P Q A B R Z)

theorem gram_apply (x y : F) :
    ‖inner ℂ (A x) (A y) - inner ℂ (T.U (A x)) (T.U (A y))‖ ≤ Z * ‖x‖ * ‖y‖ := by
  let V := T.U.comp A
  let G := (ContinuousLinearMap.adjoint A).comp A -
    (ContinuousLinearMap.adjoint V).comp V
  have he : inner ℂ (G x) y =
      inner ℂ (A x) (A y) - inner ℂ (T.U (A x)) (T.U (A y)) := by
    unfold G
    rw [sub_apply,inner_sub_left,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [← he]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((G.le_opNorm _).trans (mul_le_mul_of_nonneg_right T.gram (norm_nonneg _))) (norm_nonneg _))

theorem egorov_apply (x : F) :
    ‖P ⟨_,T.range x⟩ - T.U (Q (A x))‖ ≤ R * ‖x‖ := by
  rw [T.action]
  exact ((T.L - T.U.comp (Q.comp A)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right T.egorov (norm_nonneg _))

def onBand (a b : ℝ) (hp : IsSelfAdjoint P) (D : DiscreteBasis P) :
    CutoffMap (D.band a b) Q A B R Z where
  E := Y
  P := P
  selfAdjoint := hp
  basis := D.basis
  dom := D.dom
  eigen := D.eigen
  U := T.U
  bound := T.bound
  range := T.range
  gram := T.gram_apply
  egorov := T.egorov_apply

include T in
theorem physical (a b : ℝ) (hp : IsSelfAdjoint P) (hd : Nonempty (DiscreteBasis P)) :
    Nonempty (CutoffMap (physicalBand P a b) Q A B R Z) := by
  rw [physicalBand,dite_eq_left hd]
  exact ⟨T.onBand a b hp hd.some⟩

end OperatorMap

def OperatorEstimate (d : ℕ) (P : ℝ → Y →ₗ.[ℂ] Y) (Q A : Family (Operators F)) : Prop :=
  ∃ B R Z : ℝ, 0 ≤ B ∧ 0 ≤ Z ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    Nonempty (OperatorMap (P h) (Q h) (A h) B (R*h^(order d)) (Z*h^(d+1)))

theorem OperatorEstimate.onBand {d : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y} {Q A : Family (Operators F)}
    (ht : OperatorEstimate d P Q A) (hp : DiscreteFamily P) (a b : ℝ) :
    CutoffComparison d (bands P a b) Q A := by
  obtain ⟨B,R,Z,hB,hZ,h⟩ := ht
  refine ⟨B,R,Z,hB,hZ,?_⟩
  filter_upwards [h,hp] with t he hd
  exact he.some.physical a b hd.1 hd.2

end Symbol

namespace ActionAtlas
open Probe Selection Toroidal Symbol
open IntegralActions (Space)

variable {H E : Type} [MeasurableSpace H] [MetricSpace E] [AddCommGroup E]
    {shift : H → E → H} {n : ℕ} (A : ActionAtlas shift (n+2))
    (p : ℕ → RapidModes.Recipe (n+2)) (u : H)
    (V : PhaseBand) (P : ℝ → Y →ₗ.[ℂ] Y)

def OperatorComparison : Prop :=
  ∀ (B : Selection V A.O (A.action u)), 0 < B.m →
    ∃ (θ : ℝ → Fin B.m → Space (n+2)) (T : B.Cutoff (B.geometry (A.smooth u)).some),
      OperatorEstimate (n+2) P (B.compactCharts p (A.smooth u) θ).Q
        (RapidModes.actionCut θ (order (n+2)) T.χ)

variable {A p u V P}

theorem OperatorComparison.localComparison (ht : A.OperatorComparison p u V P)
    (hp : DiscreteFamily P) :
    A.LocalComparison p u V (bands P V.a V.b) := by
  intro B hm
  obtain ⟨θ,T,h⟩ := ht B hm
  exact ⟨θ,T,h.onBand hp V.a V.b⟩

end ActionAtlas
end BerryTabor
