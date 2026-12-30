module

public import BerryTabor.ScalarTransfer

@[expose] public section


/-! # The general eigenvalue law from local left quantization -/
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
    (F : ∀ j, L.Coordinates P j) (Z : LeftSymbols P Q H)

variable [IsLocallyFiniteMeasure μ]

include F in
omit [Nonempty T] in
theorem left_local (hW : IsCompact (closure W))
    (hc : ∀ t, LocalFourier μ (H t) (Q t) (n+2)) {k : ℕ}
    (hl : Z.Differential k) : L.Prevalent H Q := by
  by_cases h : Nonempty T
  swap
  · let g (j : ι) : OpenPrescription (coord _ ⁻¹' L.O j) 0 :=
      ⟨(L.base j).preimage (coord _).continuous,0,fun _ => contDiffOn_const⟩
    exact prevalent_of_local F hW Z.self hc g g (fun _ t => (h ⟨t⟩).elim)
  obtain ⟨N,⟨R⟩⟩ := P.finite_rack
  let r : ι → ℕ := fun _ => 2*(2*Polar.forwardOrder (n+2)) + k
  have ha (j : ι) := Z.uniform (F j).A R ((L.base j).preimage (coord _).continuous)
    (Z.local_of_differential (F j).A ((L.base j).preimage (coord _).continuous)
      (F j).closure_subset (F j).compact hl) ((F j).exactSelection R)
  choose g p h using ha
  apply prevalent_of_local F hW Z.self hc (k := r) g p
  intro u t ht a c
  let G : OriginalProducts F g p R.partition u (Q t) := {
    patch := fun j => ((F j).exactSelection R).patch ((Z.collars.family R (F j).A).op t)
    checks := fun j => h j t _ (by rw [ht]; exact (F j).energy_leaf u) }
  exact ⟨G.localProducts a c⟩

end BerryTabor.Liouville
