module

public import BerryTabor.ShiftLaw

@[expose] public section


/-! # The almost-sure interval law holds simultaneously for all paths of shifts -/
noncomputable section
namespace BerryTabor
open MeasureTheory Set Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m n d : ℕ} {a b : ℝ} {good : Ω → Prop}
  {X : Ω → ℝ → Shift m → Spectrum} {r : Ω → Profile}

/-- Exposures of the block of coefficients at the dyadic scale, as
functions of h and all shift coordinates. -/
structure ShiftedTests (μ : Measure Ω) (n : ℕ) (good : Ω → Prop)
    (X : Ω → ℝ → Shift m → Spectrum) (r : Ω → Profile) where
  E : ℝ → Shift m → Exposure μ
  k : ℕ
  C : ℝ
  K : ℝ
  hC : 0 < C
  hK : 0 < K
  hk : 2 ≤ k
  sizes : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, (E h u).Sizes (dyadicScale h) k C K (h^(n+2))
  regular : ∀ᵐ ω ∂μ, good ω →
    RoundsTo (n+2) (X ω) (fun h u => (E h u).sample ω) ∧
    ∀ s : ℝ → Shift m,
      ∀ a b : ℝ, ∀ h : a < b, ∀ p : Test,
        SmallBlocks (Band.physical h) (r ω) p (n+2) (fun h => (E h (s h)).realized ω)

namespace ShiftedTests
variable (G : ShiftedTests μ n good X r)

include G in
theorem interval (hab : a < b) (p : Test) :
    ∀ᵐ ω ∂μ, good ω → ∀ s : ℝ → Shift m,
      IntervalLaw (n+2) (fun h => X ω h (s h)) (r ω) p a b := by
  let d := n+2
  let B := Band.physical hab
  filter_upwards [G.regular, ae_shifted_deviation G.E hab p G.hC G.hK G.hk G.sizes]
    with ω hω hdev
  intro hg s
  obtain ⟨hr,hs⟩ := hω hg
  let v := fun h => roundShift d (dyadicScale h) (s h)
  let c := ∫ e, (r ω).laplace p e ∂uniformBand a b
  let f := fun h u => (G.E h u).mean B p (h^d) ω
  have hf (w : ℝ → Shift m) : Tendsto (fun h => f h (w h)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    exact (hs w a b hab p).limit
  have hm : Tendsto (fun h => f (meshPoint d h) (v h)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun t ht => ?_
    filter_upwards [(meshPoint_tendsto d).eventually
      (uniform_of_sections (f := f) hf ht)] with h hh
    exact hh _
  have hl := (hr.limit hab p s).add ((hdev s).add hm)
  simp only [Exposure.deviation, f, B, v, d, sub_add_cancel, zero_add, physical_eq] at hl
  exact hl

include G in
theorem rational :
    ∀ᵐ ω ∂μ, good ω → ∀ s : ℝ → Shift m,
      BoundedMass (n+2) (fun h => X ω h (s h)) →
      RationalLaw (n+2) (fun h => X ω h (s h)) (r ω) := by
  have hall : ∀ᵐ ω ∂μ, ∀ (a b : ℚ), a < b → ∀ p : tests,
      good ω → ∀ s : ℝ → Shift m, IntervalLaw (n+2) (fun h => X ω h (s h)) (r ω) p.val a b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun hab =>
      ae_all_iff.mpr fun p => G.interval (by exact_mod_cast hab) p.val
  filter_upwards [hall] with ω hω
  intro hg s hb a b hab p
  obtain ⟨R,_,hR⟩ := p.exists_radius
  obtain ⟨l,hl⟩ := exists_nat_gt R
  have hp : p.Supported l := fun z hz => hR z (hl.trans hz)
  refine interval_law_dense (by exact_mod_cast hab) hb p hp fun δ hδ => ?_
  obtain ⟨q,hq,hs,hh⟩ := (Test.countable_supported l).choose_spec.2 p hp δ hδ
  have hm : q ∈ tests := mem_iUnion.mpr ⟨l,hq⟩
  exact ⟨q,hs,hh,hω a b hab ⟨q,hm⟩ hg s⟩

end ShiftedTests
/-- Concrete geometric families supply the small-block estimates. -/
structure ShiftedBlocks (μ : Measure Ω) (n : ℕ) (good : Ω → Prop)
    (X : Ω → ℝ → Shift m → Spectrum) (r : Ω → Profile) where
  E : ℝ → Shift m → Exposure μ
  k : ℕ
  C : ℝ
  K : ℝ
  hC : 0 < C
  hK : 0 < K
  hk : 2 ≤ k
  sizes : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, (E h u).Sizes (dyadicScale h) k C K (h^(n+2))
  regular : ∀ᵐ ω ∂μ, good ω →
    RoundsTo (n+2) (X ω) (fun h u => (E h u).sample ω) ∧
    ∀ s : ℝ → Shift m,
      Nonempty (Rare.Scale.Family (fun h => (E h (s h)).realized ω) (r ω) n)

namespace ShiftedBlocks
variable (G : ShiftedBlocks μ n good X r)

def tests : ShiftedTests μ n good X r where
  E := G.E
  k := G.k
  C := G.C
  K := G.K
  hC := G.hC
  hK := G.hK
  hk := G.hk
  sizes := G.sizes
  regular := by
    filter_upwards [G.regular] with ω ho
    intro hg
    exact ⟨(ho hg).1,fun s _ _ hab p => ((ho hg).2 s).some.smallBlocks hab p⟩

include G in
theorem interval (hab : a < b) (p : Test) :
    ∀ᵐ ω ∂μ, good ω → ∀ s : ℝ → Shift m,
      IntervalLaw (n+2) (fun h => X ω h (s h)) (r ω) p a b := G.tests.interval hab p

include G in
theorem rational :
    ∀ᵐ ω ∂μ, good ω → ∀ s : ℝ → Shift m,
      BoundedMass (n+2) (fun h => X ω h (s h)) →
      RationalLaw (n+2) (fun h => X ω h (s h)) (r ω) := G.tests.rational

end ShiftedBlocks
end BerryTabor
