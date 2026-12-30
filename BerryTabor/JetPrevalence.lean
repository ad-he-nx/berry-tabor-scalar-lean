module

public import BerryTabor.JetLiouville
public import BerryTabor.UnityHamiltonian

@[expose] public section


/-!
# Prevalence for a fixed scalar quantization

The family index can retain all the operator data. It need not carry
a topology or a measure, and several realizations can share the same
Hamiltonian. The probability law is chosen before the background.
-/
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

def Prevalent (L : Liouville μ W ι b (n+2)) (H : T → X → ℝ)
    (Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) :=
  ∀ U ∈ 𝓝 (0 : L.foliation.atlas.Modifications),
    ∃ (ν : ProbabilityMeasure L.foliation.atlas.Modifications)
      (K : Set L.foliation.atlas.Modifications), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(ν : Measure L.foliation.atlas.Modifications), v ∈ K) ∧
      ∀ f : L.foliation.atlas.Field, (∀ a, IsCompact (f.val ⁻¹' Iic a)) →
        ∀ᵐ v ∂(ν : Measure L.foliation.atlas.Modifications),
          HasCompactSupport v.val.val ∧ L.Regular (f.val + v.val.val) ∧
          ∀ t, H t = f.val + v.val.val → Prediction μ W (H t) (Q t) (n+2)

variable [IsLocallyFiniteMeasure μ] [IsFiniteMeasure m]

include F in
omit [Nonempty T] in
theorem prevalent_of_uniform
    (hW : IsCompact (closure W)) (hs : ∀ t, ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (Q t h))
    (hc : ∀ t, KernelCalculus m P.project μ (H t) (Q t) (n+2))
    {k : ι → ℕ} (g : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) 0)
    (p : ∀ j, OpenPrescription (coord _ ⁻¹' L.O j) (k j))
    (hu : ∀ (u : L.foliation.atlas.fixed) t, H t = L.foliation.atlas.energy u →
          ∀ a c, Nonempty (L.foliation.LocalProducts (L.sliced g) (L.sliced p) u (Q t) a c)) :
    L.Prevalent H Q := by
  intro U hU
  obtain ⟨ν,K,hK,hl,hm,hh⟩ := L.product_prediction (L.sliced g) (L.sliced p) m P.project
    (Coordinates.lifted F) hW U hU
  refine ⟨ν,K,hK,hl,hm,fun f hf => ?_⟩
  filter_upwards [hh f hf] with v hv
  refine ⟨hv.1,hv.2.1,fun t ht => ?_⟩
  have he : H t = L.foliation.atlas.energy
      (L.foliation.atlas.encode (L.foliation.atlas.vary f v)) := by
    rw [ht,L.foliation.atlas.encode_energy]
    exact funext fun x => (L.foliation.atlas.vary_apply f v x).symm
  have hk := hc t
  rw [ht] at hk ⊢
  exact hv.2.2 _ (hs t) hk (fun a c _ _ => hu _ t he a c)

theorem symbol_prediction (hW : IsCompact (closure W))
    (hc : ∀ t, KernelCalculus m P.project μ (H t) (Q t) (n+2))
    (hl : LocalRule F Z) : L.Prevalent H Q := by
  obtain ⟨k,g,p,h⟩ := simultaneous F Z hl (fun u j => (F j).energy_leaf u)
  exact prevalent_of_uniform F hW Z.self hc g p h

end BerryTabor.Liouville
