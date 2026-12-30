module

public import BerryTabor.RephaseCanonicalForm

@[expose] public section


/-! # Cotangent transitions preserve the tautological form -/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary Toroidal Transport MeasureTheory Manifold Metric
open Calibration Maslov Maslov.Geometry IntegralActions Transport.Rephase
open scoped ContDiff ENNReal NNReal
variable {d b : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [MeasurableSpace M] {m : Measure M} {I : Type} {P : CotangentAtlas m d X I}
namespace CotangentAtlas
open scoped RealInnerProductSpace
variable {i j : I} {w : E d × E d}

def transit (P : CotangentAtlas m d X I) (i j : I) := P.read j ∘ P.physical i

def overlap (P : CotangentAtlas m d X I) (i j : I) :=
  P.product i ∩ (P.physical i) ⁻¹' P.domain j

def first (P : CotangentAtlas m d X I) (i j : I) := Prod.fst ∘ P.transit i j

def second (P : CotangentAtlas m d X I) (i j : I) := Prod.snd ∘ P.transit i j

theorem overlap_base (hw : w ∈ P.overlap i j) :
    w.1 ∈ ((P.chart i).into (P.chart j)).source := by
  rcases w with ⟨x,ξ⟩
  have he : P.project (P.physical i (x,ξ)) ∈ (P.chart j).e.source := hw.2
  rw [P.base _ _ hw.1.1] at he
  exact ⟨hw.1.1,he⟩

theorem first_eq (hw : w ∈ P.overlap i j) :
    P.first i j w = (P.chart i).into (P.chart j) w.1 := by
  rcases w with ⟨x,ξ⟩
  change (P.chart j).e (P.project (P.physical i (x,ξ))) = _
  rw [P.base _ _ hw.1.1]
  rfl

theorem second_eq (hw : w ∈ P.overlap i j) :
    covector ((P.chart i).into (P.chart j)) w.1 (P.second i j w) = w.2 := by
  rcases w with ⟨x,ξ⟩
  let f := (P.chart i).into (P.chart j)
  have he : P.physical i (x,covector f x (P.second i j (x,ξ))) = P.physical i (x,ξ) := by
    rw [P.covariant i j _ (overlap_base hw),← first_eq hw]
    exact P.read_back _ hw.2
  exact (P.mom i x hw.1.1 _).symm.trans
    ((congrArg (P.momentum i) he).trans (P.mom _ _ hw.1.1 _))

variable [TopologicalSpace X] [ChartedSpace (Space b) X] (h : P.Smooth b)

include h in
theorem Smooth.overlap_open (i j : I) : IsOpen (P.overlap i j) :=
  (h.back i).continuousOn.isOpen_inter_preimage (P.product_open i) (h.domain_open j)

include h in
theorem Smooth.transit_smooth (hw : w ∈ P.overlap i j) :
    ContDiffAt ℝ ∞ (P.transit i j) w :=
  (((h.forward j).contMDiffAt ((h.domain_open j).mem_nhds hw.2)).comp w
    ((h.back i).contMDiffAt ((P.product_open i).mem_nhds hw.1))).contDiffAt

include h in
theorem Smooth.tautological (hw : w ∈ P.overlap i j) :
    liouville (P.first i j) (P.second i j) w = 0 := by
  let f := (P.chart i).into (P.chart j)
  have he : P.first i j =ᶠ[𝓝 w] f ∘ Prod.fst :=
    ((h.overlap_open i j).eventually_mem hw).mono fun _ hz => first_eq hz
  have hd := (((P.chart i).into_smooth (P.chart j) (overlap_base hw)).differentiableAt
    (by simp)).hasFDerivAt.comp w hasFDerivAt_fst
  apply ContinuousLinearMap.ext
  intro u
  rw [liouville_apply,he.fderiv_eq (𝕜 := ℝ),hd.fderiv]
  exact sub_eq_zero.mpr ((covector_apply _ _ _ _).symm.trans
    (congrArg (fun z => ⟪z,u.1⟫) (second_eq hw)))

include h in
theorem Smooth.transit_canonical (hw : w ∈ P.overlap i j) :
    CanonicalAt (P.first i j) (P.second i j) w :=
  canonicalAt_of_tautological (h.transit_smooth hw).fst (h.transit_smooth hw).snd
    (((h.overlap_open i j).eventually_mem hw).mono fun _ hz => h.tautological hz)

end CotangentAtlas
end BerryTabor.Canonical.Unity
