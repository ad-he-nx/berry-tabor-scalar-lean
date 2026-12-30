module

public import BerryTabor.ScalarFamilyPrediction

@[expose] public section


/-! # Direct transfer from a physical Fourier cover and local products -/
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
omit [Nonempty T] [CompactSpace M] [BorelSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E (n+2)) ∞ M] in
theorem prevalent_of_local
    (hW : IsCompact (closure W)) (hs : ∀ t, ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q t h))
    (hc : ∀ t, LocalFourier μ (H t) (Q t) (n+2))
    {k : ι → ℕ} (g : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) 0)
    (p : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) (k j))
    (hu : ∀ (u : L.foliation.atlas.fixed) t, H t = L.foliation.atlas.energy u →
          ∀ a c, Nonempty (L.foliation.LocalProducts (L.sliced g) (L.sliced p) u (Q t) a c)) :
    L.Prevalent H Q := by
  intro U hU
  obtain ⟨_,_,hp,hq⟩ := L.transport_poisson (L.sliced g) (L.sliced p) m (Coordinates.affine F)
  obtain ⟨ν,K,hK,hl,hm,hh⟩ := hq U hU
  refine ⟨ν,K,hK,hl,hm,fun f hf => ?_⟩
  filter_upwards [hh f] with v hv
  obtain ⟨hn,ht⟩ := hp _ hv
  refine ⟨L.foliation.atlas.modification_compact hW v,?_⟩
  rw [show f.val + v.val.val = (L.foliation.atlas.vary f v).val from
    (funext (L.foliation.atlas.vary_apply f v)).symm]
  refine ⟨hn,fun t he => ?_⟩
  let u := L.foliation.atlas.encode (L.foliation.atlas.vary f v)
  have he' : H t = L.foliation.atlas.energy u := he.trans
    (L.foliation.atlas.encode_energy _).symm
  rw [he]
  apply ht (L.foliation.atlas.vary_proper L.open_chart hW hf v)
  refine ⟨he' ▸ hc t,fun a c _ _ => ?_⟩
  let G := Foliation.LocalProducts.physical _ _ _ (hu u t he' a c).some
  let I := Foliation.PhysicalData.integrate _ _ _ G
  let D := (Foliation.IntegralData.forward _ _ _ I (hs t)).some
  exact ⟨L.foliation.forwardTransport _ _ D ((hs t).mono fun _ h => h.isClosed)⟩

end BerryTabor.Liouville
