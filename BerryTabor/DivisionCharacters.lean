module

public import BerryTabor.TransportCalculus
public import BerryTabor.MatchingLocalFourierExtend

@[expose] public section


/-!
# Recovering localized operator entries from an ordinary complete symbol

I inserts a cutoff equal to one on the coordinate patch. A symbol is
read directly from the action on the corresponding characters. Only
the restrictions of these outputs to the patch are used.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierLocal.Coordinate
open MeasureTheory Topology Set Filter Function Manifold Angular UnitAddTorus
open Rare.Box (Point Label)
open scoped ContDiff ComplexConjugate

local instance instDivCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instDivProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [MeasurableSpace M] {m : Measure M}
    {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → M}
    {H : X → ℝ} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {A : Coordinate m π μ d} {a : Point d → Angle d → ℂ}
    {h : ℝ} {f g : SquareCut (Angle d)}
    {I : Vec d →L[ℂ] Lp ℂ 2 m}

def LocalCut (A : Coordinate m π μ d) (f : SquareCut (Angle d)) :=
  ContDiff ℝ ∞ (f.val ∘ project) ∧ tsupport f.val ⊆ A.domain

def Extends (A : Coordinate m π μ d) (I : Vec d →L[ℂ] Lp ℂ 2 m) :=
  ∀ f, A.LocalCut f → ∀ u, I (f.op volume u) = (A.channelOp f).adjoint u

def InDomain (A : Coordinate m π μ d) (Q : Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ f, A.LocalCut f → ∀ n : Label d, (A.channelOp f).adjoint (mFourierBasis n) ∈ Q.domain

def Characters (A : Coordinate m π μ d) (I : Vec d →L[ℂ] Lp ℂ 2 m)
    (Q : Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (h : ℝ) (a : Point d → Angle d → ℂ) :=
  ∀ n : Label d, ∃ v : Q.domain, (v : Lp ℂ 2 m) = I (mFourierBasis n) ∧
    ∀ᵐ t ∂volume, t ∈ A.domain →
      A.pull (Q v) t = a (latticePoint h n) t * (mFourierBasis n : Vec d) t

variable {Q : Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

theorem Characters.localized (hr : A.Characters I Q h a) (ha : ∀ ξ, Continuous (a ξ))
    (hg : A.LocalCut g) (n : Label d) :
    ∃ v : Q.domain, (v : Lp ℂ 2 m) = I (mFourierBasis n) ∧
      A.channelOp g (Q v) =
        g.op volume (product (mFourierBasis n) ⟨a (latticePoint h n),ha _⟩) := by
  obtain ⟨v,hv,he⟩ := hr n
  refine ⟨v,hv,?_⟩
  apply Lp.ext
  filter_upwards [he,g.op_apply (A.pull (Q v)),
    g.op_apply (product (mFourierBasis n) ⟨a (latticePoint h n),ha _⟩),
    product_apply (mFourierBasis n) ⟨a (latticePoint h n),ha _⟩] with t ht ht₁ ht₂ ht₃
  rw [channelOp,ContinuousLinearMap.comp_apply,ht₁,ht₂,ht₃]
  by_cases hu : t ∈ A.domain
  · rw [ht hu]; rfl
  · have hh : g.val t = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hu (hg.2 hz))
    simp [hh]

theorem Characters.scalar (hr : A.Characters I Q h a) (ha : ∀ ξ, Continuous (a ξ))
    (hg : A.LocalCut g) (hs : Q.IsFormalAdjoint Q)
    (l : Label d) (w : Q.domain) (hw : (w : Lp ℂ 2 m) = (A.channelOp g).adjoint (mFourierBasis l))
    (n : Label d) :
    inner ℂ (Q w) (I (mFourierBasis n)) = inner ℂ (mFourierBasis l)
      (g.op volume (product (mFourierBasis n) ⟨a (latticePoint h n),ha _⟩)) := by
  obtain ⟨v,hv,he⟩ := hr.localized ha hg n
  rw [← hv,hs w v,hw,ContinuousLinearMap.adjoint_inner_left,he]

end BerryTabor.Toroidal.FourierLocal.Coordinate
