module

public import BerryTabor.ScalarTransverse
public import BerryTabor.ScalarLocalEquation
public import BerryTabor.UnityBroadCalculus
public import BerryTabor.RephaseOriginalHessian

@[expose] public section


/-!
# Scalar Berry–Tabor theorem for classical symbols

Use position and momentum charts with the unit-frequency Fourier
convention. The angular complete-symbol estimates are used for the
elliptic bound. The finite Taylor expansion controls the localized
operator at bounded momenta. Neither assumption involves eigenvalues.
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


def Regular (f : X → ℝ) :=
  ∀ᵐ x ∂μ.restrict W, ∀ i, x ∈ range (T.A i).phase →
    ∀ g : Rare.Box.Point (n+2) → ℝ, f =ᶠ[𝓝 x] g ∘ (T.A i).action →
      (Probe.Jets.hessian g ((T.A i).action x)).det ≠ 0

variable [Nonempty T.Index] [IsFiniteMeasure m]

theorem classical (hW : IsCompact (closure W))
    (U : Set (T.Variations h hv)) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure (T.Variations h hv))
      (K : Set (T.Variations h hv)), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(ν : Measure (T.Variations h hv)), v ∈ K) ∧
      (∀ v : T.Variations h hv, T.SmoothInvariant v.val.val ∧ tsupport v.val.val ⊆ closure W) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f → (∀ a, IsCompact (f ⁻¹' Iic a)) →
        ∀ᵐ v ∂(ν : Measure (T.Variations h hv)),
          T.Regular (f + v.val.val) ∧
          ∀ q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
            (∀ᶠ a : ℝ in 𝓝[>] 0, IsSelfAdjoint (q a)) →
            BroadCalculus m P.project μ (f + v.val.val) q (n+2) →
            C.Equation (f + v.val.val) q →
              Prediction μ W (f + v.val.val) q (n+2) := by
  obtain ⟨ν,K,hK,hs,hm,hi,hh⟩ := T.transverse h hv C.rule hW U hU
  refine ⟨ν,K,hK,hs,hm,hi,fun f hf hp => ?_⟩
  filter_upwards [hh f hf hp] with v ht
  exact ⟨T.regular_original h hv ht.1,fun q hq hb he =>
    ht.2 q hq he.smooth ((hb.full hq).localFourier hq) he.realizes⟩

end BerryTabor.Canonical.Unity.TorusCover
