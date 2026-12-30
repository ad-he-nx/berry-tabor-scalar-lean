module

public import BerryTabor.SymbolJetRule
public import BerryTabor.SpanFramePhysical
public import BerryTabor.LocalProductTest

@[expose] public section


/-!
# Chart tests on actual smooth Hamiltonians

The hypothesis on the principal symbols is separated from the finite
differential rule for the lower coefficients. One moving input per action
and a principal packet calculus suffice for the reverse localization.
-/
noncomputable section
namespace BerryTabor.Polar.PhysicalPatch
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open scoped ContDiff

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {tube : Set (Space d) → Set X} {H : Space d → ℝ}
    {g : DifferentialRule O r} {p : DifferentialRule O k}
    (F : PhysicalPatch B P S O tube)

structure Tests (H : Space d → ℝ) (g : DifferentialRule O r) (p : DifferentialRule O k) : Prop where
  unit : ∀ x ∈ F.D, F.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x
  principal : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, F.energy.symbol 0 () y =
    modes (fun z _ => H z) () y
  first : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
    F.gram.symbol i () y = modes (g.term i H) () y
  second : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
    F.energy.symbol i () y = modes (p.term i H) () y
  lift : F.spans

theorem lower_mode (R : DifferentialRule O k) (H₀ : Space d → ℝ)
    (hH : ContDiffOn ℝ ∞ H O) {i : ℕ} (hi : 0 < i) (hi' : i < order d)
    {x : Space d} (hx : x ∈ O) :
    modes (rawAmplitude R.prescribe H H₀ i) () x = modes (R.term i H) () x := by
  funext l
  simp only [modes_apply,rawAmplitude,ite_eq_right hi.ne',R.agrees hH hx hi hi']

theorem Tests.checks (hH : ContDiffOn ℝ ∞ H O) (T : F.Tests H g p) :
    F.Checks H g.prescribe p.prescribe := by
  apply F.checks_of_span T.unit _ _ T.lift
  · intro x hx i hi
    by_cases hz : i = 0
    · subst i
      filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
      exact T.unit y hy
    have hp := Nat.pos_of_ne_zero hz
    filter_upwards [T.first x hx i hp hi,g.opened.mem_nhds (F.inside (F.collar hx))] with y he hy
    exact he.trans (lower_mode g 1 hH hp hi hy).symm
  · intro x hx i hi
    by_cases hz : i = 0
    · subst i
      exact T.principal x hx
    have hp := Nat.pos_of_ne_zero hz
    filter_upwards [T.second x hx i hp hi,p.opened.mem_nhds (F.inside (F.collar hx))] with y he hy
    exact he.trans (lower_mode p H hH hp hi hy).symm

end BerryTabor.Polar.PhysicalPatch
