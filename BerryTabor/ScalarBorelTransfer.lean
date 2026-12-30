module

public import BerryTabor.ScalarFamilyPrediction

@[expose] public section


/-! # A Borel sufficient set shared by all neighborhoods of zero -/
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

def UniformEvent (L : Liouville μ W ι b (n+2)) (H : T → X → ℝ)
    (Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  BerryTabor.Prevalent L.foliation.atlas.vary (fun f =>
    L.Regular f.val ∧ ((∀ a, IsCompact (f.val ⁻¹' Iic a)) →
      ∀ t, H t = f.val → Prediction μ W f.val (Q t) (n+2)))

include F in
omit [Nonempty T] [CompactSpace M] [BorelSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E (n+2)) ∞ M] in
theorem uniform_of_local
    (hs : ∀ t, ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q t h))
    (hc : ∀ t, LocalFourier μ (H t) (Q t) (n+2))
    {k : ι → ℕ} (g : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) 0)
    (p : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) (k j))
    (hu : ∀ (u : L.foliation.atlas.fixed) t, H t = L.foliation.atlas.energy u →
          ∀ a c, Nonempty (L.foliation.LocalProducts (L.sliced g) (L.sliced p) u (Q t) a c)) :
    L.UniformEvent H Q := by
  obtain ⟨B,hB,hp,hq⟩ := L.transport_poisson (L.sliced g) (L.sliced p) m (Coordinates.affine F)
  refine ⟨B,hB,fun f hf => ?_,hq⟩
  obtain ⟨hn,ht⟩ := hp _ hf
  refine ⟨hn,fun hp' t he => ?_⟩
  let u := L.foliation.atlas.encode f
  have he' : H t = L.foliation.atlas.energy u := he.trans
    (L.foliation.atlas.encode_energy _).symm
  apply ht hp'
  refine ⟨he' ▸ hc t,fun a c _ _ => ?_⟩
  let G := Foliation.LocalProducts.physical _ _ _ (hu u t he' a c).some
  let I := Foliation.PhysicalData.integrate _ _ _ G
  let D := (Foliation.IntegralData.forward _ _ _ I (hs t)).some
  exact ⟨L.foliation.forwardTransport _ _ D ((hs t).mono fun _ h => h.isClosed)⟩

end BerryTabor.Liouville
