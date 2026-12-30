module

public import BerryTabor.ScalarPullEvent
public import BerryTabor.ScalarTheoremOne

@[expose] public section


/-!
# Borel prevalence for the general scalar theorem

The sufficient Borel set can be chosen before the neighborhood of zero,
simultaneously for all smooth backgrounds and all realizations of the rule.
The Hessian conclusion is independent of quantization and properness.
-/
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


include h hv in
theorem prevalent [Nonempty T.Index] :
    BerryTabor.Prevalent Hamiltonian.vary (fun f : T.Hamiltonian =>
      T.Regular f.val ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (T.Domain i), (Probe.Jets.hessian (T.profile f.val i) y).det ≠ 0) ∧
      ∀ q : Operators m, C.JointQuantization f.val q →
        Prediction μ W f.val q (n+2) ∧ Spacings μ W f.val q (n+2)) := by
  let : IsLocallyFiniteMeasure μ := hv.locallyFinite h
  have he := Liouville.borel_quantized (T.coordinates h hv) C.rule
  refine T.pull_event h hv he ?_
  intro f hf
  have hr : T.Regular f.val := T.regular_original h hv hf.1
  refine ⟨hr,T.action_hessian h hv f.invariant hr,fun q hq => ?_⟩
  have hp := hq.elliptic.proper h f.invariant.1.continuous
  have hl := (hq.full h hv).localFourier hq.self
  have hP : Prediction μ W f.val q (n+2) :=
    hf.2 hp q hq.self hq.equation.smooth hl hq.equation.realizes
  exact ⟨hP,T.spacings h hv f.invariant hr hq hP⟩

end BerryTabor.Canonical.Unity.TorusCover
