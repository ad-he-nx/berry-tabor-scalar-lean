module

public import BerryTabor.RareRapidTransport
public import BerryTabor.Realization

@[expose] public section


/-!
# Comparison on the original local quantization

The comparison map is tested on a single action cutoff, prior to
applying any normalizing transformations. Its two estimates are the
usual compression of the Gram operator and the cutoff intertwining
error. The physical operator can be unbounded.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Symbol

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- At fixed h, compare the untransformed model Q to the physical
operator on the range of a smooth action cutoff A. -/
structure CutoffMap (S : SpectralBand) (Q A : Operators F) (B R Z : ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  P : E →ₗ.[ℂ] E
  selfAdjoint : IsSelfAdjoint P
  basis : HilbertBasis S.K ℂ E
  dom : ∀ k, basis k ∈ P.domain
  eigen : ∀ k, P ⟨basis k, dom k⟩ = (S.energy k : ℂ) • basis k
  U : F →L[ℂ] E
  bound : ‖U‖ ≤ B
  range : ∀ x, U (A x) ∈ P.domain
  gram : ∀ x y, ‖inner ℂ (A x) (A y) - inner ℂ (U (A x)) (U (A y))‖ ≤ Z * ‖x‖ * ‖y‖
  egorov : ∀ x, ‖P ⟨_,range x⟩ - U (Q (A x))‖ ≤ R * ‖x‖

attribute [instance] CutoffMap.normed CutoffMap.ip CutoffMap.complete

namespace CutoffMap

variable {S : SpectralBand} {Q A : Operators F} {B R Z : ℝ}
    (T : CutoffMap S Q A B R Z)

theorem gram_error {x y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {D C : ℝ} (hA : ‖A‖ ≤ D) (h₁ : ‖x - A x‖ ≤ C) (h₂ : ‖y - A y‖ ≤ C) :
    ‖inner ℂ x y - inner ℂ (T.U (A x)) (T.U (A y))‖ ≤ C + D*C + Z := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (A x) (A y)) _).trans
    (add_le_add ?_ (by simpa only [hx,hy,mul_one] using T.gram x y))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (A x) y) _).trans ?_
  rw [← inner_sub_left,← inner_sub_right]
  refine add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_)
  · rwa [hy,mul_one]
  · have hax : ‖A x‖ ≤ D := (A.le_opNorm _).trans (by rwa [hx,mul_one])
    exact mul_le_mul hax h₂ (norm_nonneg _) ((norm_nonneg _).trans hax)

theorem compare_error {x : F} (hx : ‖x‖ = 1) {M C C' : ℝ} (hQ : ‖Q‖ ≤ M)
    (h₁ : ‖x - A x‖ ≤ C) (h₂ : ‖Q x - A (Q x)‖ ≤ C') :
    ‖T.P ⟨_,T.range x⟩ - T.U (A (Q x))‖ ≤ R + B * (M*C+C') := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T.U (Q (A x))) _).trans
    (add_le_add (by simpa only [hx,mul_one] using T.egorov x) ?_)
  rw [← map_sub]
  refine (T.U.le_opNorm _).trans (mul_le_mul T.bound ?_ (norm_nonneg _)
    ((norm_nonneg _).trans T.bound))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q x) _).trans (add_le_add ?_ h₂)
  rw [norm_sub_rev,← map_sub]
  exact (Q.le_opNorm _).trans (mul_le_mul hQ h₁ (norm_nonneg _) ((norm_nonneg _).trans hQ))

end CutoffMap
end BerryTabor.Symbol
