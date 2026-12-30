module

public import BerryTabor.ScalarDomainPartition

@[expose] public section


/-!
# A finite list of ordinary classical coefficients

Prescribe one smooth function of position, momentum and the principal
Hamiltonian jet at each positive order. The zeroth term is the principal
Hamiltonian itself. The cutoff is fixed before the Hamiltonian varies.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Stationary Set Filter Topology MeasureTheory IntegralActions Toroidal Manifold
open Calibration Maslov Maslov.Geometry Transport Angular Division
open scoped Distributions ContDiff
variable {d n k : ℕ} {T : Type*}
    {M X : Type} [TopologicalSpace M] [ChartedSpace (E d) M] [MeasurableSpace M]
    {m : Measure M}
    {I J : Type} {P : CotangentAtlas m d X I} {D O : Set (E d)}
    {Q : T → ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {H : T → X → ℝ}
open Polar (forwardOrder)
open Function
variable {N : ℕ}


namespace ChartWindow
variable (W : ChartWindow P)

def outerCut : Plane.Cut (E d) := (Plane.cut_exists W.ρ.compact W.opened W.inner).choose

theorem outer_supported : tsupport W.outerCut.val ⊆ W.O :=
  (Plane.cut_exists W.ρ.compact W.opened W.inner).choose_spec.1

theorem equal_one {x : E d} (hx : x ∈ tsupport W.ρ.val) :
    W.outerCut.val x = 1 :=
  ((Plane.cut_exists W.ρ.compact W.opened W.inner).choose_spec.2 x hx).self_of_nhds

end ChartWindow

abbrev Slots (d k : ℕ) := PhasePoint d × Division.Field.Data (PhasePoint d) k

structure Coefficients (P : CotangentAtlas m d X I) (k N : ℕ) where
  lower : I → Fin N → Slots d k → ℂ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (lower i j) {p | p.1.1 ∈ (P.chart i).e.target}

namespace Coefficients
variable (C : Coefficients P k N) (W : ChartWindow P)
    {f : X → ℝ} {a : ℝ} {w : PhasePoint d}

def value (p : Slots d k) : ℝ := p.2 0 0

def series (z : Left.Data d × Division.Field.Data (PhasePoint d) k) : ℂ :=
  (W.outerCut.val z.1.2.1:ℂ) * ((value (z.1.2,z.2):ℂ) +
    ∑ i : Fin N, (z.1.1:ℂ)^(i.val+1) * C.lower W.i i (z.1.2,z.2))

theorem value_smooth : ContDiff ℝ ∞ (value (d := d) (k := k)) :=
  (continuousMultilinearCurryFin0 ℝ (PhasePoint d) ℝ).toContinuousLinearEquiv.contDiff.comp
    ((ContinuousLinearMap.proj 0 :
      Division.Field.Data (PhasePoint d) k →L[ℝ] (PhasePoint d [×0]→L[ℝ] ℝ)).contDiff.comp
      contDiff_snd)

theorem series_smooth : ContDiff ℝ ∞ (C.series W) := by
  let X' := Left.Data d × Division.Field.Data (PhasePoint d) k
  let q (z : X') := z.1.2.1
  let p (z : X') : Slots d k := (z.1.2,z.2)
  have hq : ContDiff ℝ ∞ q := contDiff_fst.snd.fst
  have hp : ContDiff ℝ ∞ p := contDiff_fst.snd.prodMk contDiff_snd
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hx : q z ∈ tsupport W.outerCut.val
  · have hu (i : Fin N) : ContDiffAt ℝ ∞ (C.lower W.i i ∘ p) z := by
      exact ((C.smooth _ _).contDiffAt
        (((P.chart W.i).e.open_target.preimage continuous_fst.fst).mem_nhds
          (W.outer (W.outer_supported hx)))).comp z hp.contDiffAt
    apply (Complex.ofRealCLM.contDiff.comp (W.outerCut.smooth.comp hq)).contDiffAt.mul
    apply (Complex.ofRealCLM.contDiff.comp (value_smooth.comp hp)).contDiffAt.add
    apply ContDiffAt.sum
    intro i _
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst.fst).pow _).contDiffAt.mul (hu i)
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [hq.continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)]
    with y hy
  simp [series,show W.outerCut.val y.1.2.1 = 0 from hy]

def rule : FixedRule P k where
  formula W := ⟨C.series W,C.series_smooth W⟩
  region W := tsupport W.outerCut.val
  compact W := W.outerCut.compact
  inside W := W.outer_supported

end Coefficients
end BerryTabor.Canonical.Unity
