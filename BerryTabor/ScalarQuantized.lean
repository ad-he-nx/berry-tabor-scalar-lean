module

public import BerryTabor.ScalarClassical
public import BerryTabor.ScalarLocalPrevalence

@[expose] public section


/-! # Simultaneous realizations for a prescribed scalar rule -/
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
    [IsLocallyFiniteMeasure μ]
    (F : ∀ j, L.Coordinates P j) {k : ℕ} (R : FixedRule P k)


include F

theorem quantized (hW : IsCompact (closure W))
    (U : Set L.foliation.atlas.Modifications) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure L.foliation.atlas.Modifications)
      (K : Set L.foliation.atlas.Modifications), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(ν : Measure L.foliation.atlas.Modifications), v ∈ K) ∧
      ∀ f : L.foliation.atlas.Field, (∀ a, IsCompact (f.val ⁻¹' Iic a)) →
        ∀ᵐ v ∂(ν : Measure L.foliation.atlas.Modifications),
          HasCompactSupport v.val.val ∧ L.Regular (f.val + v.val.val) ∧
          ∀ q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
            (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)) →
            SmoothDomain m (n+2) q → LocalFourier μ (f.val + v.val.val) q (n+2) →
            R.Realizes (f.val + v.val.val) q → Prediction μ W (f.val + v.val.val) q (n+2) := by
  let T := {a : (X → ℝ) × (ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) //
    (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (a.2 h)) ∧ SmoothDomain m (n+2) a.2 ∧
    LocalFourier μ a.1 a.2 (n+2) ∧ R.Realizes a.1 a.2}
  let H (t : T) := t.val.1
  let Q (t : T) := t.val.2
  have ha (V : ChartWindow P) (t : T) := t.property.2.2.2 V
  choose σ hs hp hg using ha
  let Z : LeftSymbols P Q H := {
    self := fun t => t.property.1
    dom := fun t => t.property.2.1
    σ := σ
    support := fun V => ⟨_,R.compact V,R.inside V,hs V⟩
    law := hp }
  have hz : Z.Differential k := fun V => ⟨R.formula V,hg V⟩
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := left_local F Z hW (fun t => t.property.2.2.1) hz U hU
  refine ⟨ν,K,hK,hs,hm,fun f hf => ?_⟩
  filter_upwards [hh f hf] with v hv
  exact ⟨hv.1,hv.2.1,fun q hq hd hu he => hv.2.2 ⟨(_,q),hq,hd,hu,he⟩ rfl⟩

end BerryTabor.Liouville
