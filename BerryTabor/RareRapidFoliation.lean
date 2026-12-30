module

public import BerryTabor.RareRapidCollars

@[expose] public section


/-!
# Local comparison from original, possibly overlapping, charts

Transport data are indexed by the original action charts, not by the
countable refinement or by selected cells. Germ locality identifies the
symbol obtained from each original section with the extension chosen on
the corresponding refined chart. The estimates need only hold over the
open energy band.
-/

open Filter Set Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BerryTabor.Foliation

open Rare.Box (Point)
open IntegralActions (Space coord)
open Toroidal Symbol

variable {b n d : ℕ} {X Y : Type} [MeasurableSpace X] {W : Set X} {μ : Measure X}
    {ι : Type*} [Nonempty ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

section

variable (A : Foliation μ W ι b d) (p : ι → RapidModes.Recipe d) (u : A.atlas.fixed)

def chartAction (j : ι) (x : Point d) :=
  A.atlas.energy u (A.chart (A.index j) (A.anchor j x))

theorem chartAction_eq (j : ι) (x : X) (hx : x ∈ A.U j) :
    A.chartAction u j (A.π j x) = A.atlas.energy u x :=
  (A.atlas.energy_eq u (A.fiber j x hx)).symm

theorem chartAction_read (i : ℕ) {x : Point d} (hx : x ∈ A.base i) :
    A.chartAction u (A.J i) x = (A.atlas.read i u).val x := by
  have he := A.atlas.energy_action u i _ (A.section_region _ hx)
  change A.chartAction u (A.J i) x =
    (A.atlas.read i u).val (A.π (A.J i) (A.chart (A.index (A.J i)) (A.anchor (A.J i) x))) at he
  erw [A.right_inv _ (A.base_sub _ hx)] at he
  exact he

def chartSymbols (j : ι) : RapidModes.Coefficients d :=
  ((p j).physical (order d)).val (Toroidal.lift (A.chartAction u j))

theorem chartSymbols_agree (i : ℕ) (x : Space d) (hx : coord d x ∈ A.base i) (k : ℕ) :
    RapidModes.AgreeAt () () x (A.chartSymbols p u (A.J i) k)
      ((RapidModes.physicalRecipe (p ∘ A.J) i).val (Toroidal.lift ((A.atlas.read i u).val)) k) := by
  have he : Toroidal.lift (A.chartAction u (A.J i)) () =ᶠ[𝓝 x]
      Toroidal.lift ((A.atlas.read i u).val) () := by
    filter_upwards [((A.base_open i).preimage (coord d).continuous).mem_nhds hx] with y hy
    exact A.chartAction_read u i hy
  unfold RapidModes.AgreeAt
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  funext l
  exact (((p (A.J i)).physical (order d)).rule k).localModes l |>.germ hy

def TransportsOn (P : ℝ → Y →ₗ.[ℂ] Y) (D : ι → Set (Point d)) :=
  RapidModes.ChartMaps P (fun j => coord d ⁻¹' D j) (A.chartSymbols p u) A.fullTube

def Transports (P : ℝ → Y →ₗ.[ℂ] Y) := A.TransportsOn p u P A.O

def BandTransports (P : ℝ → Y →ₗ.[ℂ] Y) (a c : ℝ) :=
  A.TransportsOn p u P (fun j => A.O j ∩ A.chartAction u j ⁻¹' Ioo a c)

end

variable {A : Foliation μ W ι b (n+2)} {p : ι → RapidModes.Recipe (n+2)}
    {u : A.atlas.fixed} {P : ℝ → Y →ₗ.[ℂ] Y} {V : PhaseBand}

theorem microlocal_on {D : ι → Set (Point (n+2))}
    (h : Nonempty (A.TransportsOn p u P D))
    (hD : ∀ i, interiorAction V A.base (A.atlas.atlas.action u) i ⊆ D (A.J i)) :
    A.atlas.atlas.Microlocal (p ∘ A.J) u V P := by
  intro B _
  obtain ⟨U,hu,hs,hsub,hsep⟩ := B.collars A.base_open (fun i => (A.atlas.atlas.smooth u i).continuous)
  have ho (i) : U i ⊆ A.base (B.κ i) := (hsub i).trans inter_subset_left
  let S (i) := coord (n+2) ⁻¹' B.cell i
  let R (i) := coord (n+2) ⁻¹' U i
  have hc (i) : IsCompact (S i) := (coord _).toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hr (i) : IsOpen (R i) := (hu i).preimage (coord _).continuous
  have hin (i) : R i ⊆ coord (n+2) ⁻¹' D (A.J (B.κ i)) :=
    preimage_mono ((hsub i).trans (hD _))
  exact RapidModes.ChartMaps.assemble h.some (κ := A.J ∘ B.κ) hc hr
    (fun i => preimage_mono (hs i)) hin (A.distinct_actions (B := B) ho hsep)
    (fun i j _ => A.distinct_tubes (B := B) ho i j)
    (fun i x hx k _ => A.chartSymbols_agree p u (B.κ i) x (B.sub i hx).1 k)

theorem microlocal (h : Nonempty (A.Transports p u P)) :
    A.atlas.atlas.Microlocal (p ∘ A.J) u V P :=
  microlocal_on (D := A.O) h (fun i => inter_subset_left.trans (A.base_sub i))

theorem band_microlocal (h : Nonempty (A.BandTransports p u P V.a V.b)) :
    A.atlas.atlas.Microlocal (p ∘ A.J) u V P := by
  apply microlocal_on (D := fun j => A.O j ∩ A.chartAction u j ⁻¹' Ioo V.a V.b) h
  intro i x hx
  refine ⟨A.base_sub _ hx.1,?_⟩
  rw [mem_preimage,A.chartAction_read u i hx.1]
  exact hx.2

end BerryTabor.Foliation
