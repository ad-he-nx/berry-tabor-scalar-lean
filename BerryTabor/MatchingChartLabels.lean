module

public import BerryTabor.ChartModel
public import BerryTabor.MatchingFrameLabels

@[expose] public section


/-!
# Comparing a chart grid with a batch of normalized boxes

An integral linear coordinate system identifies each chart's lattice with
the integer lattice. Chart positions, orientations and independent flat
shifts become a single element of the product of normalized shift cubes.
The reindexing retains chart labels and spectral multiplicities.
-/

noncomputable section

namespace BerryTabor

open MeasureTheory Set Filter Topology
open Rare.Box (Point core Label)
open Rare.Box.UnitGrid (point menu mem_all)
open Batch (Frame)

theorem RationalLaw.reindex {d : ℕ} {r : Profile} {X Y : ℝ → Spectrum}
    (hX : RationalLaw d X r)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ e : (X h).Label ≃ (Y h).Label,
      ∀ i, (X h).level i = (Y h).level (e i)) : RationalLaw d Y r := by
  intro a b hab p
  apply (hX a b hab p).congr'
  filter_upwards [he] with h hh
  obtain ⟨e,hlevel⟩ := hh
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold physicalTest unfoldedTest
  exact Fintype.prod_equiv e _ _ fun i => by rw [hlevel]

namespace ChartModel

/-- The box side length is common to all charts. The Hamiltonians and
the shifts are unconstrained across charts. -/
structure BoxCoordinates {d m : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)
    (F : Fin m → Frame d) (L : ℝ) where
  j : Fin m ≃ G.J
  e : G.E ≃L[ℝ] Point d
  lattice : ∀ x, x ∈ G.L ↔ ∃ z : Label d, e x = fun a => (z a : ℝ)
  region : ∀ k x, x ∈ G.charts.region (j k) ↔ e x ∈ core (F k).lo L

namespace BoxCoordinates

variable {d m : ℕ} {V : PhaseBand} {r : Profile} {G : ChartModel d V r}
    {F : Fin m → Frame d} {L h : ℝ} (X : BoxCoordinates G F L)

def normalized (t : ℝ) (k : Fin m) (x : Point d) :=
  G.H (t*L) (X.j k) (X.e.symm ((F k).chart L x))

def twist (h : ℝ) (k : Fin m) := (F k).twist L h (X.e (G.θ h (X.j k)))

def shifts (h : ℝ) : Shift (m*d) :=
  fun i => X.twist h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem shift_eq (h : ℝ) (k : Fin m) : Batch.shift (X.shifts h) k = X.twist h k := by
  ext i
  simp only [Batch.shift,shifts,Equiv.symm_apply_apply]

def coords (z : Label d) : G.L :=
  ⟨X.e.symm (fun a => (z a : ℝ)), (X.lattice _).mpr ⟨z,X.e.apply_symm_apply _⟩⟩

@[simp] theorem coords_eq (z : Label d) : X.e (X.coords z) = fun a => (z a : ℝ) :=
  X.e.apply_symm_apply _

theorem coords_bijective : Function.Bijective X.coords := by
  constructor
  · intro z w he
    have hu := congrArg (fun y : G.L => X.e y) he
    change X.e (X.coords z) = X.e (X.coords w) at hu
    rw [coords_eq,coords_eq] at hu
    exact funext fun a => Int.cast_injective (α := ℝ) (congrFun hu a)
  · intro x
    obtain ⟨z,hz⟩ := (X.lattice _).mp x.property
    exact ⟨z,Subtype.ext (X.e.injective ((X.coords_eq z).trans hz.symm))⟩

def relabel (h : ℝ) (k : Fin m) : Label d ≃ G.L :=
  ((F k).relabel L h (X.e (G.θ h (X.j k)))).trans
    (Equiv.ofBijective X.coords X.coords_bijective)

theorem site_eq (hL : 0 < L) (hh : 0 < h) (k : Fin m) (z : Label d) :
    X.e (Matching.site G.L h (G.θ h (X.j k)) (X.relabel h k z)) =
      (F k).chart L
        (Rare.Box.site (fun a => (Batch.shift (X.shifts h) k a : ℝ)) (h/L) z) := by
  rw [X.shift_eq,Matching.site,map_smul,map_add]
  simp only [relabel,Equiv.trans_apply,Equiv.ofBijective_apply,coords_eq]
  exact ((F k).chart_site hL hh (X.e (G.θ h (X.j k))) z).symm

theorem mem_iff (hL : 0 < L) (hh : 0 < h) (k : Fin m) (z : Label d) :
    X.relabel h k z ∈ Matching.grid G.L h (G.θ h (X.j k)) (G.charts.region (X.j k)) ↔
      Rare.Box.site (fun a => (Batch.shift (X.shifts h) k a : ℝ)) (h/L) z ∈ core 0 1 := by
  rw [Matching.mem_grid G.L hh.ne' (G.charts.compact _).isBounded,
    X.region, X.site_eq hL hh, ← (F k).chart_preimage hL]
  rfl

def labels (hL : 0 < L) (hh : 0 < h) (k : Fin m) :
    ↥(Rare.Box.UnitGrid.all (h/L) (Batch.shift (X.shifts h) k)) ≃
      ↥(Matching.grid G.L h (G.θ h (X.j k)) (G.charts.region (X.j k))) := by
  refine Equiv.ofBijective (fun i =>
    ⟨X.relabel h k i.val.val, (X.mem_iff hL hh k _).mpr (mem_all.mp i.property)⟩) ⟨?_,?_⟩
  · exact fun _ _ he => Subtype.ext (Subtype.ext
      ((X.relabel h k).injective (congrArg Subtype.val he)))
  · intro y
    obtain ⟨z,hz⟩ := (X.relabel h k).surjective y.val
    have hp := (X.mem_iff hL hh k z).mp (hz.symm ▸ y.property)
    exact ⟨⟨⟨z,menu (div_pos hh hL) hp⟩,mem_all.mpr hp⟩,Subtype.ext hz⟩

def boxes (h : ℝ) := Batch.grid (X.normalized (h/L)) (h/L) (X.shifts h)

def index (hL : 0 < L) (hh : 0 < h) : (X.boxes h).Label ≃ (G.grid h).Label :=
  (Equiv.sigmaCongrRight (X.labels hL hh)).trans (Equiv.sigmaCongrLeft
    (β := fun j => ↥(Matching.grid G.L h (G.θ h j) (G.charts.region j))) X.j)

theorem level_eq (hL : 0 < L) (hh : 0 < h) (i : (X.boxes h).Label) :
    (X.boxes h).level i = (G.grid h).level (X.index hL hh i) := by
  change X.normalized (h/L) i.1 (point (h/L) (Batch.shift (X.shifts h) i.1) i.2.val) =
    G.H h (X.j i.1) (Matching.site G.L h (G.θ h (X.j i.1)) (X.relabel h i.1 i.2.val.val))
  rw [normalized,div_mul_cancel₀ _ hL.ne',point,← X.site_eq hL hh,X.e.symm_apply_apply]

theorem reindex {ρ : Profile} (hL : 0 < L) (hs : RationalLaw d X.boxes ρ) :
    RationalLaw d G.grid ρ := by
  apply hs.reindex
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact ⟨X.index hL hh,X.level_eq hL hh⟩

end BoxCoordinates
end ChartModel
end BerryTabor
