module

public import BerryTabor.ScalarFamilyPrediction

@[expose] public section


/-!
# An individual scalar quantization for one fixed rule

A rule specifies local full symbols as functions of finite derivatives
of H, and compact position collars for the cut localizations. It contains
no spectral data, nor does it involve a choice of action coordinates.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    [BorelSpace M] {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)

open Toroidal.FourierLocal
open Polar (loss)

structure FixedRule (P : CotangentAtlas m d X I) (k : ℕ) where
  formula : ChartWindow P → SymbolLaw d k
  region : ChartWindow P → Set (E d)
  compact : ∀ W, IsCompact (region W)
  inside : ∀ W, region W ⊆ W.O

namespace FixedRule
variable (R : FixedRule P k)

def Realizes (h : X → ℝ) (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ W : ChartWindow P, ∃ σ : Plane.Spatial d,
    (∀ a x ξ, σ.val (a,x,ξ) ≠ 0 → x ∈ R.region W) ∧
    Plane.LeftFormula (P.raw W.i) q h W.ρ (forwardOrder d + loss d) σ ∧
    ∀ w : PhasePoint d, w.1 ∈ W.O →
      σ.val =ᶠ[𝓝 ((0:ℝ),w)] (R.formula W).read (h ∘ P.physical W.i)

variable [MeasurableSpace X] (μ : Measure X)

structure Scalar (h : X → ℝ) (q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) : Prop where
  self : ∀ᶠ a : ℝ in 𝓝[>] 0, IsSelfAdjoint (q a)
  smooth : SmoothDomain m d q
  elliptic : KernelCalculus m P.project μ h q d
  classical : R.Realizes h q

abbrev Examples := {a : (X → ℝ) × (ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) // R.Scalar μ a.1 a.2}

def principal (a : R.Examples μ) := a.val.1
def operator (a : R.Examples μ) := a.val.2

theorem realizes_all :
    ∃ Z : LeftSymbols P (R.operator μ) (R.principal μ), Z.Differential k := by
  let T := R.Examples μ
  have ha (W : ChartWindow P) (t : T) := t.property.classical W
  choose σ hs hp h using ha
  let Z : LeftSymbols P (R.operator μ) (R.principal μ) := {
    self := fun t => t.property.self
    dom := fun t => t.property.smooth
    σ := σ
    support := fun W => ⟨_,R.compact W,R.inside W,hs W⟩
    law := hp }
  exact ⟨Z,fun W => ⟨R.formula W,h W⟩⟩

end FixedRule
end BerryTabor.Canonical.Unity
