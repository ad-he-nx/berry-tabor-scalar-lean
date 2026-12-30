module

public import BerryTabor.LocalExactColumns

@[expose] public section


/-! # Exact local product models and their angular partition -/
noncomputable section
namespace BerryTabor.Polar.ProductPatch
open Set Filter Topology MeasureTheory IntegralActions Toroidal Angular Symbol
open Canonical.Transport UnitAddTorus
open Rare.Box (Label)


variable {d k r : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Canonical.Cross.Partition m J d X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m} {S O : Set (Space d)}
    {H : Space d → ℝ} {g : DifferentialRule O r} {p : DifferentialRule O k}
    {tube : Set (Space d) → Set X} {x : Space d} {n : ℝ → lattice d}
    (F : ProductPatch B P S O tube)

structure Readings where
  na : ℕ
  nc : ℕ
  a : Fin na → Term d
  c : Fin nc → Term d
  gram : Decomposition (forwardOrder d) F.θ (tested F.inputMap F.inputMap) a
  energy : Decomposition (forwardOrder d) F.θ (tested F.inputMap F.modelMap) c

theorem readings : Nonempty F.Readings := by
  let U := Readout.atoms B F.source F.θ (forwardOrder d)
  let V := Readout.atoms B F.target F.θ (forwardOrder d)
  have hc : U.Recharted V := F.geometry.allPairs (forwardOrder d) F.cut F.applied
  have ha : U.Recharted U := F.geometry.allPairs (forwardOrder d) F.cut F.cut
  have hv : V.Recharted V := F.geometry.allPairs (forwardOrder d) F.applied F.applied
  obtain ⟨T⟩ := U.rechart_test V hc (U.rechart_bound ha) (V.rechart_bound hv)
  exact ⟨⟨F.physical.gram.count,T.count,F.physical.gram.parts,T.parts,F.physical.gram.error,T.error⟩⟩

namespace Readings
variable {F} (R : F.Readings)

/-- Ordinary angular partition on a torus, with a different lift for
each overlap term. -/
def partition : Prop :=
  ∀ x ∈ F.D, ∃ (o : Fin R.na → Rare.Box.Point d) (v : Fin R.na → C(Angle d,ℂ)),
    (∀ i t, (R.a i).result.b ((0,x,x),t) =
      (FourierLocal.cell (o i)).indicator ((v i) ∘ FourierLocal.torus) t) ∧
    ∀ t, ∑ i, v i t = 1

theorem unit (hu : R.partition) :
    ∀ x ∈ F.D, F.physical.gram.symbol 0 () x = modes (1 : Space d → Angle d → ℝ) () x := by
  intro x hx
  obtain ⟨o,v,hv,hone⟩ := hu x hx
  have hn : 0 < forwardOrder d := by unfold forwardOrder order; omega
  rw [F.gram_series R.gram,Decomposition.series,Polar.truncate,ite_eq_left hn]
  exact AngularOutput.unit (fun i => (R.a i).result) x o v hv hone

theorem same (R' : F.Readings) :
    Decomposition.series (forwardOrder d) R.a = Decomposition.series (forwardOrder d) R'.a ∧
    Decomposition.series (forwardOrder d) R.c = Decomposition.series (forwardOrder d) R'.c := by
  rw [← F.gram_series R.gram,← F.gram_series R'.gram,← F.energy_series R.energy,
    ← F.energy_series R'.energy]
  exact ⟨rfl,rfl⟩

end Readings
end BerryTabor.Polar.ProductPatch
