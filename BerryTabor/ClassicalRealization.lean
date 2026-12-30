module

public import BerryTabor.ClassicalKernel
public import BerryTabor.ClassicalSeries
public import BerryTabor.BandStableSpectrum

@[expose] public section


/-!
# Scalar quantizations given by a complete classical symbol and a kernel

The differential order of a coefficient may increase with the index.
Only the symbol at positive parameters is supplied. The smoothing term is
given by its kernel on position space. No estimates for its operator norm,
action-variable expansions or spectral data are part of the assumptions.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Toroidal TorusCover
open scoped ContDiff

namespace ClassicalRule
variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] [BorelSpace M] {m : Measure M}
    {I : Type} {P : CotangentAtlas m d X I} {f : X → ℝ}
    {C : ClassicalRule P} {q : Operators m}

/-- A physical scalar operator with the given symbol in each chart modulo
a rapidly decaying kernel. The coefficient rule is fixed throughout the family. -/
structure Realizes (C : ClassicalRule P) (f : X → ℝ) (q : Operators m) : Prop where
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)
  local_symbol : ∀ i, ∃ a r, C.ClassicalExpansion i f a r ∧ Coefficients.KernelTest P i q a

theorem Realizes.finite [CompactSpace M] (h : C.Realizes f q) :
    C.truncate.AsymptoticQuantization f q := by
  let : IsFiniteMeasure m := P.finiteMeasure
  apply C.asymptotic_of_tests h.self
  intro i
  obtain ⟨a,r,ha,hk⟩ := h.local_symbol i
  exact ⟨a,r,ha,hk.chart⟩

end ClassicalRule

end BerryTabor.Canonical.Unity
