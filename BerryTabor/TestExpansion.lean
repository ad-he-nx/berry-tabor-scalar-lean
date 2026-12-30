module

public import BerryTabor.TestLocal

@[expose] public section


/-!
# The angular response to arbitrary smooth finite-parameter symbol families

Neither a stationary phase bound uniform in the test symbol nor a
differentiable choice of stationary-phase decompositions is assumed.
-/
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


local instance testExpansionSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance testExpansionProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (b : Symbols F.count R)

theorem varied_mixed :
    ∃ s : Series d, Mixed (forwardOrder d) F.θ F.inputMap (F.variedMap b) s := by
  let U := Readout.atoms B F.source F.θ (forwardOrder d)
  let V := Readout.atoms B (F.varied b) F.θ (forwardOrder d)
  have hc : U.Recharted V := F.geometry.allPairs (forwardOrder d) F.cut (F.appliedTo b)
  have ha : U.Recharted U := F.geometry.allPairs (forwardOrder d) F.cut F.cut
  have hv : V.Recharted V := F.geometry.allPairs (forwardOrder d) (F.appliedTo b) (F.appliedTo b)
  obtain ⟨T⟩ := U.rechart_test V hc (U.rechart_bound ha) (V.rechart_bound hv)
  exact ⟨T.symbol,T.mixed F.input_limited
    (Limited.sum (fun i => ((F.varied b i).limited F.θ).1))⟩

def response : Series d := (F.varied_mixed b).choose

theorem response_rep :
    RapidModes.Represents F.θ (forwardOrder d) (F.variedPair b) (F.response b) :=
  (F.varied_mixed b).choose_spec.rep

theorem response_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {i : ℕ} (hi : i < forwardOrder d)
    {a : V → Symbols F.count R} (ha : TestSpace.Smooth a)
    {f : V → Space d} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : V × Rare.Box.Point d =>
      Parametric.realSeries (F.response (a w.1) i () (f w.1)) (Angular.project w.2)) :=
  (F.entries R).smooth F.response_rep hi ha hf

theorem response_energy (hb : ∀ i, part i b = (F.localRule i).b) :
    F.response b = F.physical.energy.symbol := by
  have he (i : Fin F.count) : F.appliedTo b i = F.applied i := by
    unfold appliedTo applied Atom.resultColumn
    simp only [hb]
  have hm : F.variedMap b = F.modelMap := by
    simp only [variedMap,modelMap,varied,he,target]
  obtain ⟨R'⟩ := F.readings
  rw [F.energy_series R'.energy]
  have hn := (F.varied_mixed b).choose_spec
  change Mixed _ _ _ _ (F.response b) at hn
  rw [hm] at hn
  exact hn.rep.unique (R'.energy.mixed F.input_limited
    (Limited.sum (fun i => ((F.target i).limited F.θ).1))).rep

end BerryTabor.Polar.ProductPatch
