module

public import BerryTabor.RareRapidOpenSymbols

@[expose] public section


/-!
# Transport on the original open charts

An arbitrary smaller patch may use any smooth mask extending the
chart's prescription to the full action space. No compatibility
between these auxiliary choices on two patches is needed. Their
original Fourier germs agree on the patch being tested.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor

open Symbol IntegralActions

namespace Toroidal.Angular

open RapidModes

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {d k : ℕ} {P : ℝ → Y →ₗ.[ℂ] Y} {S O : Set (Space d)} {H : Space d → ℝ}
    {p : OpenPrescription O k}

def patchOfOpen (M : Mask S O) (T : UnitaryChart P S H (p.localize M)) :
    PatchMap P S (p.raw H) where
  D := T.D
  opened := T.opened
  collar := T.collar
  θ := T.θ
  U := through (torusUnitary d) T.U
  q := T.mask.coeffs (p.localize M)
  rapid := T.mask.rapid (p.localize M)
  germ x hx i hi := EventuallyEq.trans (T.mask.germ (p.localize M) x hx i hi)
    (EventuallyEq.symm (p.germ M hx EventuallyEq.rfl i hi))
  estimate := T.intertwiner.patchMap.estimate

variable {ι X : Type*} {depth : ι → ℕ} {D W : ι → Set (Space d)}
    {sym : ι → Space d → ℝ} {presc : ∀ j, OpenPrescription (W j) (depth j)}
    {tube : ι → Set (Space d) → Set X}

structure OpenCharts (P : ℝ → Y →ₗ.[ℂ] Y) (D : ι → Set (Space d))
    (sym : ι → Space d → ℝ) {W : ι → Set (Space d)} {depth : ι → ℕ}
    (presc : ∀ j, OpenPrescription (W j) (depth j))
    (tube : ι → Set (Space d) → Set X) where
  mask : ∀ c : Patch D, Mask c.K (W c.chart)
  chart : ∀ c : Patch D, UnitaryChart P c.K (sym c.chart) ((presc c.chart).localize (mask c))
  disjoint : ∀ c e : Patch D, c.chart ≠ e.chart →
    ∀ (a : TestCut (chart c).D) (b : TestCut (chart e).D),
      Disjoint (tube c.chart (tsupport a.χ)) (tube e.chart (tsupport b.χ)) →
      Remainder (d+1) (Overlap (chart c).U (chart e).U
        (actionOperator (chart c).θ a) (actionOperator (chart e).θ b))

def OpenCharts.chartMaps (T : OpenCharts P D sym presc tube) :
    ChartMaps P D (fun j => (presc j).raw (sym j)) tube where
  localMap c := patchOfOpen (T.mask c) (T.chart c)
  cross c e h a b hd := overlap_transfer (torusUnitary d) (T.disjoint c e h a b hd)

end Toroidal.Angular

namespace Foliation

open Toroidal

variable {b n d : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

section

variable (A : Foliation μ W ι b d) {k : ι → ℕ}
    (p : ∀ j, Angular.OpenPrescription (coord _ ⁻¹' A.O j) (k j))

def refineMask (i : ℕ) : Angular.Mask
    (coord d ⁻¹' closure (A.cell i)) (coord d ⁻¹' A.O (A.J i)) :=
  (Angular.Mask.exists_near ((coord d).toHomeomorph.isCompact_preimage.mpr (A.cell_compact i))
    ((A.opened _).preimage (coord d).continuous) (preimage_mono (A.cell_sub i))).some

def refinedRecipe (i : ℕ) : RapidModes.Recipe d :=
  ((p (A.J i)).localize (A.refineMask i)).recipe

theorem refined_agree (u : A.atlas.fixed) (i : ℕ) (x : Space d)
    (hx : coord d x ∈ A.base i) (m : ℕ) (hm : m < order d) :
    RapidModes.AgreeAt () () x
      ((p (A.J i)).raw (A.chartAction u (A.J i) ∘ coord _) m)
      ((RapidModes.physicalRecipe (A.refinedRecipe p) i).val
        (Toroidal.lift (A.atlas.read i u).val) m) := by
  refine (p (A.J i)).germ (A.refineMask i) (show coord d x ∈ closure (A.cell i) from
    subset_closure hx.1) (H' := (A.atlas.read i u).val ∘ coord _) ?_ m hm
  filter_upwards [((A.base_open i).preimage (coord d).continuous).mem_nhds hx] with y hy
  exact A.chartAction_read u i hy

def OpenQuantization (u : A.atlas.fixed) (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) :=
  Angular.OpenCharts P
    (fun j => coord _ ⁻¹' (A.O j ∩ A.chartAction u j ⁻¹' Ioo a c))
    (fun j => A.chartAction u j ∘ coord _) p A.fullTube

end

end Foliation
end BerryTabor
