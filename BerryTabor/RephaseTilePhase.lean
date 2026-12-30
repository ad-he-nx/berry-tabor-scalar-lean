module

public import BerryTabor.RephaseTileDensity

@[expose] public section


/-! # Standard local physical and momentum coordinates -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold
open IntegralActions Toroidal.FourierLocal Angular UnitAddTorus
open scoped ContDiff ENNReal NNReal
attribute [local instance] tileCircle tileProb
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace Tile
variable (T : Tile P)


open Classical
def localPoint := (P.product T.i).piecewise (P.physical T.i) (fun _ => P.physical T.i 0)

open Classical
def mom := (P.domain T.i).piecewise (coord d ∘ P.momentum T.i) (fun _ => 0)

def phase (z : Angle d × Rare.Box.Point d) :=
  T.localPoint (rep T.o z.1,(coord d).symm z.2)

theorem local_eq {w : E d × E d} (hw : w.1 ∈ T.V) :
    T.localPoint w = P.physical T.i w :=
  piecewise_eq_of_mem _ _ _ (show w ∈ P.product T.i from ⟨T.target hw,mem_univ _⟩)

theorem mom_eq_input {x : X} (hx : P.project x ∈ T.image) :
    T.mom x = coord d (P.momentum T.i x) :=
  piecewise_eq_of_mem _ _ _ (show x ∈ P.domain T.i from hx.1)

theorem phase_eq {t : Angle d} (ht : t ∈ T.domain) (ξ : Rare.Box.Point d) :
    T.phase (t,ξ) = P.physical T.i (rep T.o t,(coord d).symm ξ) :=
  T.local_eq (T.rep_mem_iff.mpr ht)

theorem base_eq (t : Angle d) (ht : t ∈ T.domain) (ξ : Rare.Box.Point d) :
    P.project (T.phase (t,ξ)) = T.fromChart t := by
  rw [T.phase_eq ht,P.base _ _ (T.target (T.rep_mem_iff.mpr ht))]
  rfl

theorem mom_eq (t : Angle d) (ht : t ∈ T.domain) (ξ : Rare.Box.Point d) :
    T.mom (T.phase (t,ξ)) = ξ := by
  have hh : P.project (T.phase (t,ξ)) ∈ T.image := by rw [T.base_eq _ ht]; exact T.from_maps ht
  rw [T.mom_eq_input hh,T.phase_eq ht,P.mom _ _ (T.target (T.rep_mem_iff.mpr ht)),
    ContinuousLinearEquiv.apply_symm_apply]

theorem covers (x : X) (hx : P.project x ∈ T.image) :
    ∃ t ∈ T.domain, T.phase (t,T.mom x) = x := by
  refine ⟨T.toChart (P.project x), T.maps hx, ?_⟩
  rw [T.phase_eq (T.maps hx),T.mom_eq_input hx,ContinuousLinearEquiv.symm_apply_apply,
    toChart,Function.comp_apply,rep_torus (T.cell_inside hx.2)]
  exact P.read_back _ hx.1

variable [TopologicalSpace X] [ChartedSpace (Space b) X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : P.Smooth b) (hv : P.PhaseVolume μ)

include h in
theorem local_measurable : Measurable T.localPoint :=
  (h.back T.i).continuousOn.measurable_piecewise continuous_const.continuousOn
    (P.product_open T.i).measurableSet

include h in
theorem mom_measurable : Measurable T.mom :=
  ((coord d).continuous.comp_continuousOn (h.forward T.i).continuousOn.snd).measurable_piecewise
    continuous_const.continuousOn (h.domain_open T.i).measurableSet


end Tile
end BerryTabor.Canonical.Unity

