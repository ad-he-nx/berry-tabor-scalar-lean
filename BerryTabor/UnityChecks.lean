module

public import BerryTabor.UnityShrink

@[expose] public section


/-! # The four forward checks on a smaller patch -/

noncomputable section
namespace BerryTabor.Polar
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O S' O' : Set (Space d)}
    {H H' : Space d → ℝ} {g : OpenPrescription O r} {p : OpenPrescription O k}
    {tube tube' : Set (Space d) → Set X}

namespace ProductPatch
variable (F : ProductPatch B P S O tube)
    (hs : S' ⊆ O') (hi : O' ⊆ F.D) (ho : IsOpen O')
    (ht : ∀ L ⊆ O', IsCompact L → tube L ⊆ tube' L)


theorem restrict_checks (hS : S' ⊆ S) (hH : EqOn H H' O') (c : F.physical.Checks H g p) :
    (F.restrict hs hi ho ht).physical.Checks H'
      (g.restrict ho (hi.trans F.inside)) (p.restrict ho (hi.trans F.inside)) := by
  refine ⟨fun x hx => c.unit x (hi hx),?_,?_,c.mean_restrict ho hi⟩
  · intro x hx i h
    filter_upwards [c.first_germ x (hS hx) i h,
      g.restrict_germ ho (hi.trans F.inside) hH (show EqOn (1 : Space d → ℝ) 1 O' from fun _ _ => rfl) (hs hx) i]
      with y h₁ h₂
    exact h₁.trans h₂
  · intro x hx i h
    filter_upwards [c.second_germ x (hS hx) i h,
      p.restrict_germ ho (hi.trans F.inside) hH hH (hs hx) i] with y h₁ h₂
    exact h₁.trans h₂

end ProductPatch
end BerryTabor.Polar
