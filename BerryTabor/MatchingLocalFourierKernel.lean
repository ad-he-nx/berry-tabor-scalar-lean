module

public import BerryTabor.MatchingLocalFourierWeak
public import BerryTabor.MatchingLocalFourierLeft

@[expose] public section


/-!
# Left coordinate representations of scalar elliptic operators

Only the values of the physical operator on smooth chart test waves
enter the local formula. A single operator-norm error for every fixed
localization allows the smooth off-chart kernels. Self-adjointness moves
these equalities onto the entire physical domain.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Topology Set Filter Function Manifold Angular
open Rare.Box (Point Label)
open scoped ContDiff

open UnitAddTorus
local instance instKernelCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instKernelProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}

namespace Coordinate
variable (A : Coordinate m π μ d)

def LeftFormula (a : ℝ → Point d → Angle d → ℂ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ f g : SquareCut (Angle d),
    ContDiff ℝ ∞ (f.val ∘ project) → tsupport f.val ⊆ A.domain →
    ContDiff ℝ ∞ (g.val ∘ project) → tsupport g.val ⊆ A.domain →
    (∀ t ∈ tsupport f.val, g.val =ᶠ[𝓝 t] 1) →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ R : Vec d →L[ℂ] Lp ℂ 2 m, ‖R‖ ≤ h*E ∧
        ∀ n : Label d, ∃ v : (P h).domain,
          (v : Lp ℂ 2 m) = (A.channelOp f).adjoint (mFourierBasis n) ∧
          P h v = (A.channelOp g).adjoint (left (a h) h (plane f n)) + R (mFourierBasis n)

structure ClassicalChart (H : X → ℝ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) where
  symbol : Classical d
  regular : symbol.Regular
  same : ∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = symbol.val t ξ
  lower : ℝ → Point d → Angle d → ℂ
  controlled : symbol.Lower lower
  formula : A.LeftFormula (fun h => symbol.total (lower h) h) P

namespace ClassicalChart

variable {A} {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (S : A.ClassicalChart H P)

theorem tested {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsFormalAdjoint (Q h)) :
    A.Formula (transposeMode (S.symbol.fullMode S.lower)) Q := by
  intro f g hf hf' hg hg' hn
  obtain ⟨E,hE,he⟩ := S.formula f g hf hf' hg hg' hn
  obtain ⟨D,hD,hd⟩ := S.symbol.total_bound S.controlled
  refine ⟨E,hE,?_⟩
  filter_upwards [he,hs,hd,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he hs ha (hh : 0 < h) (hh' : h < 1)
  obtain ⟨R,hR,hr⟩ := he
  intro v
  refine ⟨A.channelOp f (Q h v) - R.adjoint (v:Lp ℂ 2 m),?_,?_⟩
  · apply dual_test (a := fun h => S.symbol.total (S.lower h) h)
      S.symbol.temperate hD ha hh hh'.le f hf
    intro n
    obtain ⟨x,hx,hx'⟩ := hr n
    refine ⟨_,left_entries S.symbol.temperate hD ha hh hh'.le f hf n,?_⟩
    have hu := hs x v
    rw [hx,hx',inner_add_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_right R] at hu
    rw [coeff,inner_sub_right,← hu,add_sub_cancel_right]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  refine (R.adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul hR (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
    (mul_nonneg hh.le hE)

include S in
theorem weak_formal {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsFormalAdjoint (Q h)) :
    Nonempty (A.WeakChart H Q) := by
  obtain ⟨r,hr⟩ := S.symbol.order S.regular S.controlled
  exact ⟨⟨S.symbol.principal,S.same,_,r,S.symbol.order_transpose S.regular hr,S.tested hs⟩⟩

include S in
theorem weak (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) :
    Nonempty (A.WeakChart H P) := by
  apply S.weak_formal
  filter_upwards [hs] with h hh
  have hu := LinearPMap.adjoint_isFormalAdjoint hh.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hh] at hu

end ClassicalChart
end Coordinate
end BerryTabor.Toroidal.FourierLocal
