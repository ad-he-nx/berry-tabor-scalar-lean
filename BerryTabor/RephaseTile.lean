module

public import BerryTabor.RephaseCotangent
public import BerryTabor.UnityCollars
public import BerryTabor.DivisionCharacters
public import BerryTabor.DivisionModulation

@[expose] public section


/-!
# A native configuration patch contained in one angular cell

Both the measuring patch and the support of the larger spatial cutoff
are inside the cell. The cotangent momentum is therefore unchanged
when passing to the unit-period torus.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
local instance tileCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance tileProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}


structure Tile (P : CotangentAtlas m d X I) extends ChartWindow P where
  o : Rare.Box.Point d
  small : O ⊆ interior (cell o)
  V : Set (E d)
  inner_open : IsOpen V
  inside : V ⊆ O
  one : ∀ x ∈ V, ρ.val x = 1
  bound : ∀ x, |ρ.val x| ≤ 1

namespace Tile
variable (T : Tile P)

def image := (P.chart T.i).e.source ∩ (P.chart T.i).e ⁻¹' T.V
def domain := torus '' T.V
def fromChart := (P.chart T.i).e.symm ∘ rep T.o
def toChart := torus ∘ (P.chart T.i).e

theorem cover (P : CotangentAtlas m d X I) (x : M) : ∃ T : Tile P, x ∈ T.image := by
  obtain ⟨i,hi⟩ := P.cover x
  let y := (P.chart i).e x
  let O := (P.chart i).e.target ∩ interior (cell (origin y))
  have ho : IsOpen O := (P.chart i).e.open_target.inter isOpen_interior
  have hy : y ∈ O := ⟨(P.chart i).e.map_source hi,nearBox_cell _ (nearBox_mem _)⟩
  obtain ⟨W,hw,hyW,hWO,hW⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := y)) ho (singleton_subset_iff.mpr hy)
  obtain ⟨V,hv,hyV,hVW,-⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := y)) hw hyW
  obtain ⟨f,hf,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hw isClosed_closure hVW
  have ht : tsupport f = closure W := congrArg closure hs
  let ρ : Plane.Cut (E d) := ⟨f,hf,show IsCompact (tsupport f) from ht.symm ▸ hW⟩
  let T : Tile P := {
    i := i
    ρ := ρ
    O := O
    opened := ho
    inner := by change tsupport f ⊆ O; rw [ht]; exact hWO
    outer := inter_subset_left
    o := origin y
    small := inter_subset_right
    V := V
    inner_open := hv
    inside := subset_closure.trans (hVW.trans (subset_closure.trans hWO))
    one := fun u hu => (he u).mp (subset_closure hu)
    bound := fun u => le_trans (le_of_eq (abs_of_nonneg (hb (mem_range_self u)).1))
      (hb (mem_range_self u)).2 }
  exact ⟨T,hi,hyV (mem_singleton y)⟩

theorem cell_inside : T.V ⊆ cell T.o := T.inside.trans (T.small.trans interior_subset)

theorem target : T.V ⊆ (P.chart T.i).e.target := T.inside.trans T.outer

theorem open_image : IsOpen T.image :=
  (P.chart T.i).e.continuousOn.isOpen_inter_preimage (P.chart T.i).e.open_source T.inner_open

theorem open_domain : IsOpen T.domain :=
  ((project_open d).comp (coord d).toHomeomorph.isOpenMap) _ T.inner_open

theorem rep_mem_iff {t : Angle d} : rep T.o t ∈ T.V ↔ t ∈ T.domain := by
  constructor
  · intro ht
    exact ⟨_,ht,torus_rep _ _⟩
  rintro ⟨x,hx,rfl⟩
  rwa [rep_torus (T.cell_inside hx)]

theorem mem_domain {x : E d} (hx : x ∈ cell T.o) : torus x ∈ T.domain ↔ x ∈ T.V := by
  rw [← T.rep_mem_iff,rep_torus hx]

theorem maps : MapsTo T.toChart T.image T.domain := fun _ h => ⟨_,h.2,rfl⟩

theorem from_maps : MapsTo T.fromChart T.domain T.image := by
  intro t ht
  have hx := T.rep_mem_iff.mpr ht
  refine ⟨(P.chart T.i).e.map_target (T.target hx),?_⟩
  rwa [mem_preimage,fromChart,Function.comp_apply,(P.chart T.i).e.right_inv (T.target hx)]

theorem inverse : LeftInvOn T.toChart T.fromChart T.domain := by
  intro t ht
  rw [toChart,fromChart,Function.comp_apply,Function.comp_apply,
    (P.chart T.i).e.right_inv (T.target (T.rep_mem_iff.mpr ht)),torus_rep]

theorem right : RightInvOn T.toChart T.fromChart T.image := by
  intro x hx
  rw [toChart,fromChart,Function.comp_apply,Function.comp_apply,
    rep_torus (T.cell_inside hx.2),(P.chart T.i).e.left_inv hx.1]

end Tile
end BerryTabor.Canonical.Unity
