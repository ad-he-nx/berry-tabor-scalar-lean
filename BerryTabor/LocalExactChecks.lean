module

public import BerryTabor.LocalExactReadings

@[expose] public section


/-! # Checking only the exact compact left models -/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport UnitAddTorus
open Rare.Box (Label)
open scoped ContDiff


variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : DifferentialRule O r} {p : DifferentialRule O k}
    {tube : Set (Space d) → Set X} {x : Space d} {n : ℝ → lattice d}
    (F : ProductPatch B P S O tube)

/-- Differential identities are required only in positive orders.
The leading Gram symbol, leading energy and the compatibility equations
will instead be deduced from the first three conditions. -/
structure Conditions (H : Space d → ℝ) (g : DifferentialRule O r) (p : DifferentialRule O k)
    (R : F.Readings) : Prop where
  partition : R.partition
  principal : F.principal H
  lifts : F.modelSpan
  lower_gram : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
    Decomposition.series (forwardOrder d) R.a i () y = modes (g.term i H) () y
  lower_energy : ∀ x ∈ S, ∀ i, 0 < i → i < order d → ∀ᶠ y in 𝓝 x,
    Decomposition.series (forwardOrder d) R.c i () y = modes (p.term i H) () y

theorem checks {R : F.Readings} (h : F.Conditions H g p R)
    (hs : ContDiffOn ℝ ∞ H O) : F.physical.Checks H g.prescribe p.prescribe := by
  have hu := R.unit h.partition
  have ht := F.leading h.principal (F.normalized_of_unit h.lifts hu)
  have ha := F.input_limited
  have hl := F.output_limited
  have hm := mixed_means_of_sample (F.physical.gram.mixed ha ha)
    (F.physical.energy.mixed ha hl) (F.physical.square.mixed hl hl)
    F.opened hu (F.span_transfer h.lifts)
  refine ⟨hu,?_,?_,hm⟩
  · intro x hx i hi
    by_cases hz : i = 0
    · subst i
      filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
      exact hu y hy
    have hp := Nat.pos_of_ne_zero hz
    rw [F.gram_series R.gram]
    filter_upwards [h.lower_gram x hx i hp hi,g.opened.mem_nhds (F.inside (F.collar hx))] with y he hy
    exact he.trans (PhysicalPatch.lower_mode g 1 hs hp hi hy).symm
  · intro x hx i hi
    by_cases hz : i = 0
    · subst i
      filter_upwards [F.opened.mem_nhds (F.collar hx)] with y hy
      exact (F.physical.leading_of_samples ht hy).2
    have hp := Nat.pos_of_ne_zero hz
    rw [F.energy_series R.energy]
    filter_upwards [h.lower_energy x hx i hp hi,p.opened.mem_nhds (F.inside (F.collar hx))] with y he hy
    exact he.trans (PhysicalPatch.lower_mode p H hs hp hi hy).symm

end BerryTabor.Polar.ProductPatch
