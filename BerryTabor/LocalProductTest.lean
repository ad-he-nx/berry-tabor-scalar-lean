module

public import BerryTabor.ReadingLinkPairs
public import BerryTabor.TransportPhysicalTest
public import BerryTabor.LocalProductColumns
public import BerryTabor.LocalSymbolReadout

@[expose] public section


/-!
# A physically localized chart from compact left products

Cut the preliminary column by the phase-space symbol a. The second symbol
b represents P applied after this cutoff. The same geometry works for the
two amplitudes. Both are constructed by exact integration.
-/
noncomputable section
namespace BerryTabor.Polar
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport

variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {tube : Set (Space d) → Set X}

structure ProductPatch (B : Canonical.Cross.Partition m J d X)
    (P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m) (S : Set (Space d))
    (O : Set (Space d))
    (tube : Set (Space d) → Set X) where
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  inside : D ⊆ O
  θ : Offset d
  count : ℕ
  atoms : Fin count → Atom B P D tube
  localRule : ∀ i, ProductRule (atoms i).U P (forwardOrder d + loss d)
  geometry : Atom.Geometry atoms θ

namespace ProductPatch
variable (F : ProductPatch B P S O tube)

def cut (i : Fin F.count) := (F.atoms i).input (F.localRule i)
def applied (i : Fin F.count) := (F.atoms i).resultColumn (F.localRule i)
def source (i : Fin F.count) := (F.atoms i).changeColumn (F.cut i)
def target (i : Fin F.count) := (F.atoms i).changeColumn (F.applied i)

def energy : Readout B F.θ (∑ i, (F.source i).second F.θ) (forwardOrder d) :=
  Readout.from_estimate F.target F.θ (forwardOrder d) _ (Atom.product_sum F.atoms F.localRule F.θ)

set_option maxHeartbeats 650000 in
def physical : PhysicalPatch B P S O tube where
  D := F.D
  opened := F.opened
  collar := F.collar
  inside := F.inside
  θ := F.θ
  count := F.count
  atoms := F.source
  image := F.energy
  aa := F.geometry.allPairs (forwardOrder d) F.cut F.cut
  al := F.geometry.allPairs (forwardOrder d) F.cut F.applied
  ll := F.geometry.allPairs (forwardOrder d) F.applied F.applied

end ProductPatch
end BerryTabor.Polar
