module

public import BerryTabor.ScalarSymbolBounds
public import BerryTabor.UnityQuantizationTest

@[expose] public section


/-!
# Finite classical expansions on configuration charts

The principal coefficient is the Hamiltonian. All positive coefficients
are obtained by the same prescribed differential rule for all backgrounds.
Uniformity is local in the position variable, tested by all spatial cutoffs.
The remainder can vary discontinuously with the semiclassical parameter.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Topology Set Filter Function MeasureTheory Stationary IntegralActions Toroidal
open Transport Toroidal.FourierLocal Manifold
open scoped ContDiff
variable {d n k N : ℕ} {r : ℝ}
    {a b : ℝ → PhasePoint d → ℂ}
variable {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M} {I : Type} {P : CotangentAtlas m d X I} {W : ChartWindow P}
    {C : Coefficients P k N} {f : X → ℝ} {q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

def LocalOrder (U : Set (E d)) (r : ℝ) (a : ℝ → PhasePoint d → ℂ) : Prop :=
  ∀ χ : Plane.Cut (E d), tsupport χ.val ⊆ U → UniformSymbol r (outputSymbol χ a)

namespace Coefficients

def raw (C : Coefficients P k N) (i : I) (f : X → ℝ) (j : Fin N) (w : PhasePoint d) : ℂ :=
  C.lower i j (w,Division.Field.field k (f ∘ P.physical i) w)

def chartTop (P : CotangentAtlas m d X I) (i : I) (f : X → ℝ) (w : PhasePoint d) : ℂ :=
  f (P.physical i w)

structure ExpansionAt (C : Coefficients P k N) (i : I) (f : X → ℝ)
    (a b : ℝ → PhasePoint d → ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  elliptic : ∀ K : Set (E d), IsCompact K → K ⊆ (P.chart i).e.target →
    ∃ A c : ℝ, 0 < A ∧ 0 ≤ c ∧
      ∀ x ∈ K, ∀ ξ, symbolWeight r (coord d ξ) ≤ A * (f (P.physical i (x,ξ)) + c)
  principal : LocalOrder (P.chart i).e.target r (fun _ => chartTop P i f)
  rest : ∀ j, LocalOrder (P.chart i).e.target r (fun _ => C.raw i f j)
  residual : LocalOrder (P.chart i).e.target r b
  expansion : ∀ᶠ h : ℝ in 𝓝[≥] 0, ∀ w : PhasePoint d, w.1 ∈ (P.chart i).e.target →
    a h w = chartTop P i f w +
      (∑ j : Fin N, (h:ℂ)^(j.val+1) * C.raw i f j w) + (h:ℂ)^(N+1)*b h w

structure AsymptoticQuantization [BorelSpace M] (C : Coefficients P k N) (f : X → ℝ)
    (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  order : 9*d+9 ≤ N+1
  chart : ∀ i, ∃ a b r, C.ExpansionAt i f a b r ∧ ChartTest P i q a

end Coefficients
end BerryTabor.Canonical.Unity
