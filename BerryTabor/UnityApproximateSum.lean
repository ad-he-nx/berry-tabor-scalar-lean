module

public import BerryTabor.UnityApproximate

@[expose] public section


/-!
# Summing tested characters with a bounded error

First subtract the full error from the localized physical column.
Both the adjoint matrix element and the error matrix element are
bounded functionals of the input vector. They can be summed against
the Fourier coefficients of any smooth test vector.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m} {R : Vec d →L[ℂ] Vec d}
    {Q : Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {p : Point d → ℝ} {D : ℝ}

namespace CharactersApprox

variable (hr : A.CharactersApprox I Q h a R)

include hr

theorem localized (ha : ∀ ξ, Continuous (a ξ))
    (hg : A.LocalCut g) (n : Label d) :
    ∃ v : Q.domain, (v : Lp ℂ 2 m) = I (mFourierBasis n) ∧
      A.channelOp g (Q v) - g.op volume (R (mFourierBasis n)) =
        g.op volume (product (mFourierBasis n) ⟨a (latticePoint h n),ha _⟩) := by
  obtain ⟨v,hv,he⟩ := hr n
  refine ⟨v,hv,?_⟩
  rw [channelOp,ContinuousLinearMap.comp_apply,← map_sub]
  apply Lp.ext
  filter_upwards [he,g.op_apply (A.pull (Q v) - R (mFourierBasis n)),
    Lp.coeFn_sub (A.pull (Q v)) (R (mFourierBasis n)),
    g.op_apply (product (mFourierBasis n) ⟨a (latticePoint h n),ha _⟩),
    product_apply (mFourierBasis n) ⟨a (latticePoint h n),ha _⟩] with t ht ht₁ hs ht₂ ht₃
  rw [ht₁,ht₂,ht₃,hs,Pi.sub_apply]
  by_cases hu : t ∈ A.domain
  · rw [ht hu,add_sub_cancel_right]; rfl
  · have hh : g.val t = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hu (hg.2 hz))
    simp [hh]

theorem coefficients (hi : A.Extends I)
    (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : A.LocalCut f) (hg : A.LocalCut g) (hs : Q.IsFormalAdjoint Q) (hd : A.InDomain Q)
    (n : Label d) (v : Q.domain)
    (hv : (v : Lp ℂ 2 m) = (A.channelOp f).adjoint (mFourierBasis n)) :
    A.channelOp g (Q v) - g.op volume (R (plane f n)) = g.op volume (left a h (plane f n)) := by
  apply Matching.coeff_ext mFourierBasis
  intro l
  let w : Q.domain := ⟨_,hd g hg l⟩
  have hw : (w : Lp ℂ 2 m) = (A.channelOp g).adjoint (mFourierBasis l) := rfl
  let F : Vec d →L[ℂ] ℂ := (innerSL ℂ (Q w)).comp I -
    (innerSL ℂ (mFourierBasis l : Vec d)).comp ((g.op volume).comp R)
  have he (z : Vec d) : F z = inner ℂ (Q w) (I z) -
      inner ℂ (mFourierBasis l) (g.op volume (R z)) := rfl
  have hscalar (j : Label d) : F (mFourierBasis j) =
      innerSL ℂ (mFourierBasis l : Vec d) (g.op volume
        (product (mFourierBasis j) ⟨a (latticePoint h j),ha.continuous _⟩)) := by
    obtain ⟨u,hu,hu'⟩ := hr.localized ha.continuous hg j
    rw [he,← hu,hs w u,hw,ContinuousLinearMap.adjoint_inner_left,← inner_sub_right,hu']
    rfl
  have hx := F.hasSum (synthesis (plane f n))
  have hy : HasSum (planeOutput a ha.continuous h (plane f n)) (left a h (plane f n)) := by
    rw [left,dite_eq_left ha.continuous]
    exact (planeOutput_summable hp hD ha.bound hh hh' f hf.1 n).hasSum
  have hz := (innerSL ℂ (mFourierBasis l : Vec d)).hasSum ((g.op volume).hasSum hy)
  have ht : F (plane f n) =
      inner ℂ (mFourierBasis l) (g.op volume (left a h (plane f n))) := by
    refine HasSum.unique ?_ hz
    simpa only [planeOutput,map_smul,hscalar] using! hx
  rw [he,plane,hi f hf,← hv,hs w v,hw,ContinuousLinearMap.adjoint_inner_left,
    ← inner_sub_right] at ht
  exact ht

theorem inserted (hi : A.Extends I)
    (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : A.LocalCut f) (hg : A.LocalCut g) (hs : Q.IsFormalAdjoint Q) (hd : A.InDomain Q)
    (n : Label d) (v : Q.domain)
    (hv : (v : Lp ℂ 2 m) = (A.channelOp f).adjoint (mFourierBasis n)) :
    (A.channelOp g).adjoint (A.pull (Q v)) =
      (A.channelOp g).adjoint (left a h (plane f n)) + (A.channelOp g).adjoint (R (plane f n)) := by
  rw [← sub_eq_iff_eq_add,channelOp,ContinuousLinearMap.adjoint_comp,g.selfAdjoint,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← map_sub]
  exact congrArg A.pull.adjoint (hr.coefficients hi hp hD ha hh hh' hf hg hs hd n v hv)

end CharactersApprox
end BerryTabor.Toroidal.FourierLocal.Coordinate
