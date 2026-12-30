module

public import BerryTabor.ScalarJoint
public import BerryTabor.RephaseManifold

@[expose] public section


/-!
# Scalar Berry–Tabor on a closed configuration manifold

The configuration charts carry the square root of a smooth positive
density. The phase space, its topology, smooth atlas and Liouville
measure are constructed from those charts. A single law works for every
smooth invariant background and every operator family realizing the
prescribed coefficients on the perturbed Hamiltonian.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity.PositionAtlas
open MeasureTheory Set Filter Topology Manifold Stationary IntegralActions
open Toroidal TorusCover
open scoped ContDiff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {ι : Type*}
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    (F : PositionAtlas m (n+2) I) {W : Set F.Phase}
    (T : TorusCover F.phaseVolume W F.cotangent ι)
    {k N : ℕ} (C : Coefficients F.cotangent k N)
    (ho : IsOpen W) (hw : W.Nonempty) (hc : IsCompact (closure W))


include ho hw hc

theorem scalar : T.ScalarLaw C.JointQuantization := by
  let : Nonempty F.Phase := hw.to_subtype.map Subtype.val
  exact T.joint F.smooth F.measured C hc (ho.measure_pos F.phaseVolume hw).ne'

theorem berry_tabor (U : Set T.Variation) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure T.Variation) (K : Set T.Variation),
      IsCompact K ∧ K ⊆ U ∧ (∀ᵐ v ∂(ν : Measure T.Variation), v ∈ K) ∧
      ∀ f : F.Phase → ℝ, T.SmoothInvariant f →
        ∀ᵐ v ∂(ν : Measure T.Variation), ∀ q : Operators m, C.JointQuantization (f + v.val) q →
          (∀ i, ContDiffOn ℝ ∞ (T.profile (f + v.val) i) (T.Domain i) ∧
            (∀ x ∈ range (T.A i).phase,
              (f + v.val) x = T.profile (f + v.val) i ((T.A i).action x)) ∧
            ∀ᵐ y ∂volume.restrict (T.Domain i),
              (Probe.Jets.hessian (T.profile (f + v.val) i) y).det ≠ 0) ∧
          Prediction F.phaseVolume W (f + v.val) q (n+2) :=
  (F.scalar T C ho hw hc).direct F.smooth F.measured U hU

theorem smooth_symbol : T.ScalarLaw C.ClassicalQuantization :=
  (F.scalar T C ho hw hc).mono fun _ _ hq => hq.joint

end BerryTabor.Canonical.Unity.PositionAtlas
