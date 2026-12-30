module

public import BerryTabor.SelectionGrid
public import BerryTabor.MatchingGradientCharts

@[expose] public section


/-! # Constructing the actual Euclidean chart geometry -/
noncomputable section
namespace BerryTabor.Selection
open MeasureTheory Set Probe
open scoped ContDiff
open Rare.Box (Point core partial₀)

variable {n : ℕ} {V : PhaseBand} {O : ℕ → Set (Point (n+2))} {f : ℕ → Point (n+2) → ℝ}
    (B : Selection V O f)

theorem geometry (hf : ∀ j, ContDiff ℝ ∞ (f j)) : Nonempty B.Geometry := by
  obtain ⟨g,D,M,C,hD,hM,hC,p,hp,_,hs,hc,he,hd⟩ :=
    Jets.smooth_charts B.F (f := f ∘ B.κ) (fun i => hf _) B.patch
  refine ⟨D,M,C,hD,hM,hC,p,hp,g,hs,hc,he,?_⟩
  intro i x k
  rw [(hd i x).fderiv, real_inner_comm]
  rfl

end BerryTabor.Selection
