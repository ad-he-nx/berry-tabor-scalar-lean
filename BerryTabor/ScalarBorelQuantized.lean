module

public import BerryTabor.ScalarClassical
public import BerryTabor.ScalarBorelLocal
public import BerryTabor.ScalarQuantized

@[expose] public section


/-! # A Borel event uniform in both the operators and the witnessing measures -/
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

theorem borel_quantized :
    BerryTabor.Prevalent L.foliation.atlas.vary (fun f =>
      L.Regular f.val ∧ ((∀ a, IsCompact (f.val ⁻¹' Iic a)) →
        ∀ q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
          (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (q h)) →
          SmoothDomain m (n+2) q → LocalFourier μ f.val q (n+2) →
          R.Realizes f.val q → Prediction μ W f.val q (n+2))) := by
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
  obtain ⟨B,hB,hp,hq⟩ := borel_local F Z (fun t => t.property.2.2.1) hz
  refine ⟨B,hB,fun f hf => ?_,hq⟩
  obtain ⟨hr,ht⟩ := hp _ hf
  exact ⟨hr,fun hc q hs hd hu he => ht hc ⟨(_,q),hs,hd,hu,he⟩ rfl⟩

end BerryTabor.Liouville
