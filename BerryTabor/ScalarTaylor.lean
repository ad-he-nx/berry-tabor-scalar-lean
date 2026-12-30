module

public import BerryTabor.ScalarCoefficients

@[expose] public section


/-! # A smooth Taylor symbol with polynomial growth, including its derivatives -/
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


namespace Coefficients
variable (C : Coefficients P k N) (W : ChartWindow P) (f : X → ℝ)

def leading (W : ChartWindow P) (f : X → ℝ) (w : PhasePoint d) : ℂ :=
  (W.outerCut.val w.1:ℂ) * (f (P.physical W.i w):ℂ)

def term (i : Fin N) (w : PhasePoint d) : ℂ :=
  (W.outerCut.val w.1:ℂ) * C.lower W.i i (w,Division.Field.field k (f ∘ P.physical W.i) w)

def polynomial (z : Left.Data d) : ℂ :=
  leading W f z.2 + ∑ i : Fin N, (z.1:ℂ)^(i.val+1) * C.term W f i z.2

structure Growth : Prop where
  top : HasTemperateGrowth (leading W f)
  rest : ∀ i, HasTemperateGrowth (C.term W f i)

theorem polynomial_eq :
    C.polynomial W f = (C.rule.formula W).read (f ∘ P.physical W.i) := by
  funext z
  change _ = C.series W (z,Division.Field.field k (f ∘ P.physical W.i) z.2)
  have he : value (z.2,Division.Field.field k (f ∘ P.physical W.i) z.2) =
      f (P.physical W.i z.2) := rfl
  simp only [polynomial,series,he,mul_add,Finset.mul_sum,leading,term]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem growth (hg : C.Growth W f) : HasTemperateGrowth (C.polynomial W f) := by
  have hh : HasTemperateGrowth (fun z : Left.Data d => (z.1:ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (ContinuousLinearMap.fst ℝ ℝ (PhasePoint d)).hasTemperateGrowth
  have hp := (ContinuousLinearMap.snd ℝ ℝ (PhasePoint d)).hasTemperateGrowth
  apply (hg.top.comp hp).add
  apply HasTemperateGrowth.sum
  intro i _
  exact (hh.pow (i.val+1)).mul ((hg.rest i).comp hp)

theorem support (a : ℝ) (x ξ : E d) (hn : C.polynomial W f (a,x,ξ) ≠ 0) :
    x ∈ tsupport W.outerCut.val := by
  apply subset_tsupport W.outerCut.val
  intro h
  exact hn (by simp [polynomial,leading,term,show W.outerCut.val x = 0 from h])

def symbol (hg : C.Growth W f) : Plane.Spatial d where
  val := C.polynomial W f
  smooth := (C.growth W f hg).1
  foot := ⟨_,W.outerCut.compact,C.support W f⟩

theorem principal (w : PhasePoint d) (hw : w.1 ∈ tsupport W.ρ.val) :
    C.polynomial W f (0,w) = (f (P.physical W.i w):ℂ) := by
  simp [polynomial,leading,W.equal_one hw]

end Coefficients
end BerryTabor.Canonical.Unity
