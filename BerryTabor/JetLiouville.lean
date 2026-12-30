module

public import BerryTabor.JetChart
public import BerryTabor.UnityProducts
public import BerryTabor.UnityReindex
public import BerryTabor.RephaseRegular
public import BerryTabor.RephaseExactSelection

@[expose] public section


/-! # Prescriptions chosen simultaneously on the regular part -/
noncomputable section
namespace BerryTabor.Liouville
open MeasureTheory Set Filter Topology TopologicalSpace Manifold Stationary IntegralActions
open Canonical Canonical.Unity Canonical.Unity.ActionCoordinates Canonical.Calibration
open Toroidal Angular Toroidal.FourierLocal
open scoped ContDiff
variable {n b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E (n+2)) M]
    [MeasurableSpace M] {m : Measure M} {I : Type}
    [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] {μ : Measure X}
    {W : Set X} {ι : Type*} {L : Liouville μ W ι b (n+2)}
    {P : CotangentAtlas m (n+2) X I} {j : ι}
    [IsManifold 𝓘(ℝ,Space b) ∞ X] [SecondCountableTopology X] [Nonempty X]
    [T2Space X] [BorelSpace X] [Nonempty ι]
    [CompactSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M]
    {T : Type*} [Nonempty T]
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
    (F : ∀ j, L.Coordinates P j) (Z : ChartSymbols P Q H)

def LocalRule : Prop :=
  ∀ j, ∃ k, Z.Local (F j).A (coord _ ⁻¹' L.O j) k

theorem simultaneous (hl : LocalRule F Z)
    (he : ∀ (u : L.foliation.atlas.fixed) j,
      Leaves (F j).A.tube (coord _ ⁻¹' L.O j) (L.foliation.atlas.energy u)
        ((F j).hamiltonian (L.foliation.atlas.energy u))) :
    ∃ (k : ι → ℕ) (g : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) 0)
      (p : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) (k j)),
        ∀ (u : L.foliation.atlas.fixed) t, H t = L.foliation.atlas.energy u →
          ∀ a c, Nonempty (L.foliation.LocalProducts (L.sliced g) (L.sliced p) u (Q t) a c) := by
  obtain ⟨N,⟨R⟩⟩ := P.finite_rack
  choose k hk using hl
  have ha (j : ι) := Z.uniform (F j).A R ((L.base j).preimage (coord _).continuous)
    (hk j) ((F j).exactSelection R)
  choose g p h using ha
  refine ⟨k,g,p,fun u t ht a c => ?_⟩
  let G : OriginalProducts F g p R.partition u (Q t) := {
    patch := fun j => ((F j).exactSelection R).patch ((Z.family R (F j).A).op t)
    checks := fun j => h j t _ (ht.symm ▸ he u j) }
  exact ⟨G.localProducts a c⟩

end BerryTabor.Liouville
