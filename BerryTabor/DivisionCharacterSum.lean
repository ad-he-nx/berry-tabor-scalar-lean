module

public import BerryTabor.DivisionCharacters

@[expose] public section


/-! # Summing the localized matrix elements by adjointness -/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

attribute [local instance] instDivCircle instDivProb

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m}

variable {Q : Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {p : Point d → ℝ} {D : ℝ}

theorem Characters.paired (hr : A.Characters I Q h a) (hp : Temperate p)
    (hD : 0 ≤ D) (ha : AngularBounds p D a) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : A.LocalCut f) (hg : A.LocalCut g) (hs : Q.IsFormalAdjoint Q)
    (l : Label d) (w : Q.domain) (hw : (w : Lp ℂ 2 m) = (A.channelOp g).adjoint (mFourierBasis l))
    (n : Label d) :
    inner ℂ (Q w) (I (plane f n)) = inner ℂ (mFourierBasis l)
      (g.op volume (left a h (plane f n))) := by
  have hx := (innerSL ℂ (Q w)).hasSum (I.hasSum (synthesis (plane f n)))
  have hy : HasSum (planeOutput a ha.continuous h (plane f n))
      (left a h (plane f n)) := by
    rw [left,dite_eq_left ha.continuous]
    exact (planeOutput_summable hp hD ha.bound hh hh' f hf.1 n).hasSum
  have hz := (innerSL ℂ (mFourierBasis l : Vec d)).hasSum ((g.op volume).hasSum hy)
  refine HasSum.unique ?_ hz
  have hscalar (j : Label d) : innerSL ℂ (Q w) (I (mFourierBasis j)) =
      innerSL ℂ (mFourierBasis l : Vec d) (g.op volume
        (product (mFourierBasis j) ⟨a (latticePoint h j),ha.continuous _⟩)) :=
    hr.scalar ha.continuous hg hs l w hw j
  simpa only [planeOutput,map_smul,hscalar] using! hx

theorem Characters.coefficients (hr : A.Characters I Q h a) (hi : A.Extends I)
    (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : A.LocalCut f) (hg : A.LocalCut g) (hs : Q.IsFormalAdjoint Q) (hd : A.InDomain Q)
    (n : Label d) (v : Q.domain)
    (hv : (v : Lp ℂ 2 m) = (A.channelOp f).adjoint (mFourierBasis n)) :
    A.channelOp g (Q v) = g.op volume (left a h (plane f n)) := by
  apply Matching.coeff_ext mFourierBasis
  intro l
  let w : Q.domain := ⟨_,hd g hg l⟩
  have he := hr.paired hp hD ha hh hh' hf hg hs l w rfl n
  rw [plane,hi f hf,← hv,hs w v] at he
  change inner ℂ (mFourierBasis l) _ = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact he

theorem Characters.inserted (hr : A.Characters I Q h a) (hi : A.Extends I)
    (hp : Temperate p) (hD : 0 ≤ D) (ha : AngularBounds p D a) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : A.LocalCut f) (hg : A.LocalCut g) (hs : Q.IsFormalAdjoint Q) (hd : A.InDomain Q)
    (n : Label d) (v : Q.domain)
    (hv : (v : Lp ℂ 2 m) = (A.channelOp f).adjoint (mFourierBasis n)) :
    (A.channelOp g).adjoint (A.pull (Q v)) =
      (A.channelOp g).adjoint (left a h (plane f n)) := by
  rw [channelOp,ContinuousLinearMap.adjoint_comp,g.selfAdjoint,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  exact congrArg A.pull.adjoint (hr.coefficients hi hp hD ha hh hh' hf hg hs hd n v hv)

end BerryTabor.Toroidal.FourierLocal.Coordinate
