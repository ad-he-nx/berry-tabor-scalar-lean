module

public import BerryTabor.LocalProductTest

@[expose] public section


/-!
# Restricting compact products to a smaller open action chart

All amplitudes, cutoffs, twist, and measured columns are unchanged.
Only the set of action parameters and the physical tube certificates
are replaced. Consequently the three extracted symbols remain fixed.
-/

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


def restrictAtom (i : Fin F.count) : Atom B P O' tube' where
  U := (F.atoms i).U
  move := (F.atoms i).move
  dom := (F.atoms i).dom
  q := (F.atoms i).q
  p := (F.atoms i).p
  r := (F.atoms i).r
  t := (F.atoms i).t
  G := (F.atoms i).G
  W := (F.atoms i).W
  C := (F.atoms i).C
  geometric L hL hc w hw hv :=
    ht L hL hc ((F.atoms i).geometric L (hL.trans hi) hc w hw hv)

theorem restrict_geometry : Atom.Geometry (F.restrictAtom hi ht) F.θ := by
  intro j i k
  obtain ⟨G⟩ := F.geometry j i k
  exact ⟨⟨G.chart,G.covers,G.F,G.smooth,G.agrees,G.S,G.aligned_left,G.aligned_right,G.joined⟩⟩

def restrict : ProductPatch B P S' O' tube' where
  D := O'
  opened := ho
  collar := hs
  inside := Subset.rfl
  θ := F.θ
  count := F.count
  atoms := F.restrictAtom hi ht
  localRule := F.localRule
  geometry := F.restrict_geometry hi ht

theorem restrict_gram :
    (F.restrict hs hi ho ht).physical.gram.symbol = F.physical.gram.symbol := rfl
theorem restrict_energy :
    (F.restrict hs hi ho ht).physical.energy.symbol = F.physical.energy.symbol := rfl
theorem restrict_square :
    (F.restrict hs hi ho ht).physical.square.symbol = F.physical.square.symbol := rfl

end ProductPatch
end BerryTabor.Polar
