module

public import BerryTabor.TestAppliedLinear
public import BerryTabor.TestSpaceSymbol

@[expose] public section


/-! # Exact compression against variable compact left symbols -/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Canonical Canonical.Transport Canonical.Transport.Test
open Stationary MeasureTheory Set Topology Filter IntegralActions Toroidal UnitAddTorus Symbol
open scoped Distributions ContDiff
open Rare.Box (Label)

variable {d n : ℕ} {R : TopologicalSpace.Compacts (Left.Data d)} {h : ℝ}
variable {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {tube : Set (Space d) → Set X}
    (F : ProductPatch B P S O tube)


local instance testLocalSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance testLocalProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (b : Symbols F.count R)

def appliedTo (i : Fin F.count) : (F.atoms i).W.Column :=
  ((F.atoms i).C.image (smooth_part i b) (compact_part i b)).choose

def varied (i : Fin F.count) := (F.atoms i).changeColumn (F.appliedTo b i)
def variedMap := ∑ i, (F.varied b i).first F.θ

theorem on_mode (hh : 0 < h) (i : Fin F.count) (z : Label d) :
    ∃ L : Symbols F.count R →L[ℝ] Lp ℂ 2 m, ∀ b,
      L b = (F.varied b i).first F.θ h (mFourierLp 2 z) := by
  let T := F.atoms i
  let I := actionPoint F.θ h z
  obtain ⟨hu,hc⟩ := T.C.regular h I
  let u := hc.toSchwartzMap hu
  let A := continuousMap hh i u R
  let D := T.U.insert.restrictScalars ℝ
  refine ⟨D.comp ((columnScale d T.t h) • A),fun b => ?_⟩
  let c := F.appliedTo b i
  have he : T.C.Image c (part i b) :=
    (T.C.image (smooth_part i b) (compact_part i b)).choose_spec
  have ha : A b = rawVector T.G.smooth c.smooth c.compact T.t h I :=
    apply_eq hh i b u (state_mem T.G.smooth c.smooth c.compact T.t h I) (he.1 h hh I)
  rw [ContinuousLinearMap.comp_apply,smul_apply,ha,Atom.first,
    ContinuousLinearMap.comp_apply,Window.Column.A,operator_column _ _ _ _ _ hh]
  rfl

theorem on_column (R : TopologicalSpace.Compacts (Left.Data d)) (hh : 0 < h)
    (v : lattice d) :
    ∃ L : Symbols F.count R →L[ℝ] Lp ℂ 2 m, ∀ b,
      L b = fourier (F.variedMap b) h (e () v) := by
  obtain ⟨z,rfl⟩ := (integerAction d).surjective v
  choose L hL using fun i => F.on_mode (R := R) hh i z
  refine ⟨∑ i, L i,fun b => ?_⟩
  rw [Polar.fourier_apply,variedMap]
  simp only [sum_apply,Finset.sum_apply,hL]

def variedPair (b : Symbols F.count R) := pair (fourier F.inputMap) (fourier (F.variedMap b))

theorem entries (R : TopologicalSpace.Compacts (Left.Data d)) :
    TestSpace.LinearEntries (F.variedPair (R := R)) := by
  intro h hh u v
  obtain ⟨L,hL⟩ := F.on_column R hh v
  refine ⟨((innerSL ℂ (fourier F.inputMap h (e () u))).restrictScalars ℝ).comp L,fun b => ?_⟩
  rw [ContinuousLinearMap.comp_apply,hL,variedPair,pair,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

end BerryTabor.Polar.ProductPatch
