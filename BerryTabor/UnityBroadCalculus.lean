module

public import BerryTabor.UnityBroadOrder
public import BerryTabor.SameOrderConfiguration

@[expose] public section


/-!
# From ordinary full-order symbol estimates to local Fourier charts

Here the symbol on the left has a remainder of the same momentum order.
Testing against smooth compactly supported charts gives the full right
Fourier matrix on the physical domain, with no change of principal symbol.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus IntegralActions
open Rare.Box (Point Label)
open scoped ContDiff
variable {d : ℕ} {r : ℝ}

variable {a : ℝ → Point d → Angle d → ℂ} {f : Angle d → Point d → ℝ}
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M} [CompactSpace M] [BorelSpace M] [IsFiniteMeasure m]
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}


local instance instBroadChartCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instBroadChartProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Coordinate

variable {A : Coordinate m π μ d}

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure m] in
theorem LeftFormula.right {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (ho : A.LeftFormula a P)
    (hb : ∃ (p : Point d → ℝ) (C : ℝ), Temperate p ∧ 0 ≤ C ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, AngularBounds p C (a h))
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (P h).IsFormalAdjoint (Q h)) :
    A.Formula (transposeMode (FourierTable a)) Q := by
  intro f g hf hf' hg hg' hn
  obtain ⟨E,hE,he⟩ := ho f g hf hf' hg hg' hn
  obtain ⟨p,D,hp,hD,hd⟩ := hb
  refine ⟨E,hE,?_⟩
  filter_upwards [he,hs,hd,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he hs ha (hh : 0 < h) (hh' : h < 1)
  obtain ⟨R,hR,hr⟩ := he
  intro v
  refine ⟨A.channelOp f (Q h v) - R.adjoint (v:Lp ℂ 2 m),?_,?_⟩
  · apply dual_test hp hD ha hh hh'.le f hf
    intro n
    obtain ⟨x,hx,hx'⟩ := hr n
    refine ⟨_,left_entries hp hD ha hh hh'.le f hf n,?_⟩
    have hu := hs x v
    rw [hx,hx',inner_add_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_right R] at hu
    rw [coeff,inner_sub_right,← hu,add_sub_cancel_right]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  refine (R.adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul hR (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
    (mul_nonneg hh.le hE)

theorem Ordinary.fullChart (ho : A.Ordinary a P)
    (he : BroadEstimates a f r)
    (same : ∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = f t ξ)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : Nonempty (A.FullChart H P) := by
  obtain ⟨m,hm⟩ := he.order
  refine ⟨⟨he.classical.principal,same,_,m,hm,
    (ho.kernelFormula hs he.angular).leftFormula.right he.angular ?_⟩⟩
  filter_upwards [hs] with h hh
  have ht := LinearPMap.adjoint_isFormalAdjoint hh.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hh] at ht

end Coordinate

def BroadCalculus (m : Measure M) [IsFiniteMeasure m] (π : X → M) (μ : Measure X)
    (H : X → ℝ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (d : ℕ) [ChartedSpace (Model d) M] : Prop :=
  Measurable π ∧ ∀ x, ∃ A : Coordinate m π μ d, x ∈ A.image ∧
    ∃ (a : ℝ → Point d → Angle d → ℂ) (f : Angle d → Point d → ℝ) (r : ℝ),
      BroadEstimates a f r ∧ (∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = f t ξ) ∧ A.Ordinary a P

theorem BroadCalculus.full (h : BroadCalculus m π μ H P d)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : FullConfiguration m π μ H P d := by
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨A,hx,_,_,_,he,hf,ho⟩ := h.2 x
  exact ⟨A,hx,ho.fullChart he hf hs⟩

end BerryTabor.Toroidal.FourierLocal
