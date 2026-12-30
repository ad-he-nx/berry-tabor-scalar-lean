module

public import BerryTabor.UnitySlice

@[expose] public section


/-!
# One product on each original action chart suffices for every band

No new prescription is selected on the smaller charts. Restriction
preserves the physical columns and all retained coefficients.
-/

noncomputable section
namespace BerryTabor.Liouville
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Canonical Canonical.Unity Canonical.Unity.ActionCoordinates Canonical.Calibration
open Toroidal Angular
open scoped ContDiff
variable {n b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {L : Liouville μ W ι b (n+2)}
    {P : CotangentAtlas m (n+2) X I} {j : ι}
    [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X]
    [Nonempty ι] {r k : ι → ℕ} {N : ℕ}
    {B : Canonical.Cross.Partition m (Fin N) (n+2) X}
    {Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    {u : L.foliation.atlas.fixed}
    (F : ∀ j, L.Coordinates P j)
    (g : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) (r j))
    (p : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) (k j))


structure OriginalProducts (B : Canonical.Cross.Partition m (Fin N) (n+2) X)
    (u : L.foliation.atlas.fixed) (Q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) where
  patch : ∀ j, Polar.ProductPatch B Q (coord _ ⁻¹' L.O j) (coord _ ⁻¹' L.O j) (F j).A.tube
  checks : ∀ j, (patch j).physical.Checks
    ((F j).hamiltonian (L.foliation.atlas.energy u)) (g j) (p j)

namespace OriginalProducts
variable {F g p} (Z : OriginalProducts F g p B u Q) (a c : ℝ)

def localProducts : L.foliation.LocalProducts (L.sliced g) (L.sliced p) u Q a c where
  size := N
  base := B
  atlas e := (Z.patch e.chart.1).restrict (fun _ hx => (e.inside hx).1)
    ((L.slice_sub e.chart).trans (Z.patch e.chart.1).collar) (L.slice_open e.chart)
    (fun _ hk _ => ((F e.chart.1).slice_tube (s := e.chart) hk).subset)
  checks e := (Z.patch e.chart.1).restrict_checks _ _ _ _
    (fun _ hx => L.slice_sub e.chart (e.inside hx).1)
    ((F e.chart.1).slice_energy (s := e.chart) u) (Z.checks e.chart.1)

end OriginalProducts
end BerryTabor.Liouville
