module

public import BerryTabor.ScalarEllipticLaw
public import BerryTabor.ScalarDirect
public import BerryTabor.DivisionWindowApproxFull
public import BerryTabor.UnityClassicalQuantization

@[expose] public section


/-! # The general scalar theorem with unrestricted bounded local operator errors -/
noncomputable section
namespace BerryTabor.Canonical.Unity.TorusCover
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space ((n+2)+(n+2))) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {P : CotangentAtlas m (n+2) X I}
    [IsManifold 𝓘(ℝ,Space ((n+2)+(n+2))) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X]
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    (T : TorusCover μ W P ι) (h : P.Smooth ((n+2)+(n+2))) (hv : P.PhaseVolume μ)
    {k : ℕ} {N : ℕ} (C : Coefficients P k N)
open Rare.Box (Point)


include h hv

theorem joint (hW : IsCompact (closure W)) (hw : μ W ≠ 0) :
    T.ScalarLaw C.JointQuantization := by
  refine T.of_elliptic h hv C hW hw (fun _ _ hq => hq.elliptic) ?_
  intro f q hq
  exact ⟨hq.equation,hq.self,(hq.full h hv).localFourier hq.self⟩

theorem classical_quantization (hW : IsCompact (closure W)) (hw : μ W ≠ 0) :
    T.ScalarLaw C.ClassicalQuantization :=
  (T.joint h hv C hW hw).mono fun _ _ hq => hq.joint

end BerryTabor.Canonical.Unity.TorusCover
