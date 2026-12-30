module

public import BerryTabor.RareRapidTorus
public import BerryTabor.RareRapidAtlasMaps

@[expose] public section


/-!
# Physical intertwiners from single angle tori

The original chart has one operator from ordinary Haar L² into the
physical space. Tests are classical action multipliers. The expansion
for the physical Egorov estimate is computed from a smooth angular
prescription and one compact action mask.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal.Angular

open Symbol IntegralActions RapidModes

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d k : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y} {S : Set (Space d)} {H : Space d → ℝ}
    {p : Prescription d k}

structure Intertwiner (P : ℝ → Y →ₗ.[ℂ] Y) (S : Set (Space d))
    (H : Space d → ℝ) (p : Prescription d k) where
  mask : Collar S H
  D : Set (Space d)
  opened : IsOpen D
  collar : S ⊆ D
  θ : Offset d
  U : ℝ → Physical d →L[ℂ] Y
  estimate : ∀ a : TestCut D,
    MapEstimate d P (mask.weyl p θ) (actionOperator θ a) U

def Intertwiner.patchMap (D : Intertwiner P S H p) :
    PatchMap P S ((p.recipe.physical (order d)).val (fun _ => H)) where
  D := D.D
  opened := D.opened
  collar := D.collar
  θ := D.θ
  U := through (torusUnitary d) D.U
  q := D.mask.coeffs p
  rapid := D.mask.rapid p
  germ := D.mask.germ p
  estimate a := MapEstimate.transfer (torusUnitary d) (D.estimate a)

variable {ι X : Type*} {depth : ι → ℕ} {O : ι → Set (Space d)}
    {sym : ι → Space d → ℝ} {presc : ∀ j, Prescription d (depth j)}
    {tube : ι → Set (Space d) → Set X}

structure Transports (P : ℝ → Y →ₗ.[ℂ] Y) (O : ι → Set (Space d))
    (sym : ι → Space d → ℝ) {depth : ι → ℕ} (presc : ∀ j, Prescription d (depth j))
    (tube : ι → Set (Space d) → Set X) where
  localMap : ∀ c : Patch O, Intertwiner P c.K (sym c.chart) (presc c.chart)
  cross : ∀ c e : Patch O, c.chart ≠ e.chart →
    ∀ (a : TestCut (localMap c).D) (b : TestCut (localMap e).D),
      Disjoint (tube c.chart (tsupport a.χ)) (tube e.chart (tsupport b.χ)) →
      Remainder (d+1) (Overlap (localMap c).U (localMap e).U
        (actionOperator (localMap c).θ a) (actionOperator (localMap e).θ b))

def Transports.chartMaps (T : Transports P O sym presc tube) :
    ChartMaps P O (fun j => ((presc j).recipe.physical (order d)).val (fun _ => sym j)) tube where
  localMap c := (T.localMap c).patchMap
  cross c e h a b hd := overlap_transfer (torusUnitary d) (T.cross c e h a b hd)

end BerryTabor.Toroidal.Angular
