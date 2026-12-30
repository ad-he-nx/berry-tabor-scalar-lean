module

public import BerryTabor.ScalarQuantized
public import BerryTabor.UnityEstimates
public import BerryTabor.RephaseOriginal
public import BerryTabor.RephaseFinite

@[expose] public section


/-! # The transverse measure for the original family of regular tori -/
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
    {k : ℕ} (R : FixedRule P k)


def SmoothInvariant (f : X → ℝ) :=
  ContMDiff 𝓘(ℝ,Space ((n+2)+(n+2))) 𝓘(ℝ,ℝ) ∞ f ∧
  ∀ x y, T.sameLeaf x y → f x = f y

variable [Nonempty T.Index]

abbrev Variations := (T.liouville h hv).foliation.atlas.Modifications

omit [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E (n+2)) ∞ M] in
theorem fields (f : X → ℝ) :
    (∃ g : (T.liouville h hv).foliation.atlas.Field, g.val = f) ↔ T.SmoothInvariant f := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨((T.liouville h hv).smooth_iff _).mpr g.smooth,fun x y he =>
      g.invariant ((T.leaf h hv x y).mpr he)⟩
  rintro ⟨hs,hi⟩
  exact ⟨⟨f,((T.liouville h hv).smooth_iff _).mp hs,
    fun x y he => hi x y ((T.leaf h hv x y).mp he)⟩,rfl⟩

theorem transverse (hW : IsCompact (closure W))
    (U : Set (T.Variations h hv)) (hU : U ∈ 𝓝 0) :
    ∃ (ν : ProbabilityMeasure (T.Variations h hv))
      (K : Set (T.Variations h hv)), IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ v ∂(ν : Measure (T.Variations h hv)), v ∈ K) ∧
      (∀ v : T.Variations h hv, T.SmoothInvariant v.val.val ∧ tsupport v.val.val ⊆ closure W) ∧
      ∀ f : X → ℝ, T.SmoothInvariant f → (∀ a, IsCompact (f ⁻¹' Iic a)) →
        ∀ᵐ v ∂(ν : Measure (T.Variations h hv)),
          (T.liouville h hv).Regular (f + v.val.val) ∧
          ∀ q : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m,
            (∀ᶠ a : ℝ in 𝓝[>] 0, IsSelfAdjoint (q a)) →
            SmoothDomain m (n+2) q → LocalFourier μ (f + v.val.val) q (n+2) →
            R.Realizes (f + v.val.val) q → Prediction μ W (f + v.val.val) q (n+2) := by
  have := hv.locallyFinite h
  obtain ⟨ν,K,hK,hs,hm,hh⟩ := Liouville.quantized (T.coordinates h hv) R hW U hU
  refine ⟨ν,K,hK,hs,hm,fun v => ⟨(T.fields h hv _).mp ⟨v.val,rfl⟩,v.property⟩,?_⟩
  intro f hf hp
  obtain ⟨g,rfl⟩ := (T.fields h hv f).mpr hf
  exact (hh g hp).mono fun _ hv' => hv'.2

end BerryTabor.Canonical.Unity.TorusCover
