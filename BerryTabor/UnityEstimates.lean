module

public import BerryTabor.UnityResidualOrder
public import BerryTabor.DivisionOrdinary

@[expose] public section


/-!
# Obtaining the closed-manifold calculus from ordinary symbol estimates

Use a positive real order on each chart, a scalar principal symbol and
a first-order remainder in the usual lower momentum class. The angular
and mixed bounds and the properness of the classical sublevels follow.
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


namespace Coordinate
variable (A : Coordinate m π μ d)

def kernelChartOfEstimates (he : SymbolEstimates a f r)
    (same : ∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = f t ξ)
    (hk : A.KernelFormula a P) : A.KernelChart H P where
  symbol := he.classical
  regular := he.regular
  same := same
  lower := SymbolEstimates.residual a
  controlled := he.lower
  formula := by rw [he.total]; exact hk

def kernelChartOfOrdinary (he : SymbolEstimates a f r)
    (same : ∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = f t ξ)
    (ho : A.Ordinary a P)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : A.KernelChart H P :=
  A.kernelChartOfEstimates he same (ho.kernelFormula hs he.angular)

end Coordinate

def OrdinaryCalculus (m : Measure M) [IsFiniteMeasure m] (π : X → M) (μ : Measure X)
    (H : X → ℝ) (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (d : ℕ) [ChartedSpace (Model d) M] : Prop :=
  Measurable π ∧ ∀ x, ∃ A : Coordinate m π μ d, x ∈ A.image ∧
    ∃ (a : ℝ → Point d → Angle d → ℂ) (f : Angle d → Point d → ℝ) (r : ℝ),
      SymbolEstimates a f r ∧ (∀ t ∈ A.domain, ∀ ξ, H (A.phase (t,ξ)) = f t ξ) ∧ A.Ordinary a P

theorem OrdinaryCalculus.kernel (h : OrdinaryCalculus m π μ H P d)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h)) : KernelCalculus m π μ H P d := by
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨A,hx,_,_,_,he,hf,ho⟩ := h.2 x
  exact ⟨A,hx,⟨A.kernelChartOfOrdinary he hf ho hs⟩⟩

end BerryTabor.Toroidal.FourierLocal
