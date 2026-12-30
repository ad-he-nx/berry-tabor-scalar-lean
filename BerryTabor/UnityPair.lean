module

public import BerryTabor.UnityChannel

@[expose] public section


/-!
# All-order physical pair coefficients with angular identity

The tested operator is the actual composition of the Euclidean column
with the source insertion. The auxiliary localization in the left
configuration chart does not enter the statement of the expansion.
-/
noncomputable section
namespace BerryTabor.Canonical.Unity
open Set Filter Topology Stationary IntegralActions Toroidal Maslov Maslov.Geometry
open Calibration Calibration.Configurations Transport
open Rare.Box (Label)
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {D : Set (E d)} {ι : Type*} {C : Configurations D ι}
    {c : C.Choice} {S : C.Primitive}
open Transport.Integral
open scoped RealInnerProductSpace

variable {L R : Site c S}
open MeasureTheory UnitAddTorus Angular
variable {M X : Type} [MeasurableSpace M] {m : Measure M}
    {U V : Source m d X}
local instance sampleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sampleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Channel
variable (T : Channel L R U V)

theorem measured (a : L.W.Column) (b : R.W.Column)
    (h : ℝ) (hh : 0 < h) (z w : Label d) :
    tested (L.map U a) (R.map V b) h z w =
      Integral.matrix c.offset T.conn.φ (T.amplitude a b) h z w := by
  rw [tested,Site.map,Site.map,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Window.Column.A,Window.Column.A,operator_column _ _ _ _ _ hh,
    operator_column _ _ _ _ _ hh]
  exact T.scalar a b h hh _ _

include T in
theorem expansion {a : L.W.Column} {b : R.W.Column} {g h : Angle d × E d → ℂ}
    (hl : L.Profile a g) (hr : R.Profile b h) :
    Nonempty (Expansion c.offset D (tested (L.map U a) (R.map V b))
      (fun x => conj (g x) * h x)) := by
  have he (x : E d × E d) (hx : L.both R x) :
      T.amplitude a b (L.point R x) = T.conn.raw a b x * (1 : Angle d × E d → ℂ) (down x) := by
    rw [T.graph a b _ hx,Pi.one_apply,mul_one]
  obtain ⟨A⟩ := T.conn.angular hl hr (T.amplitude_smooth a b)
    (T.amplitude_compact a b) (T.supports a b) he
  exact ⟨A.change Subset.rfl (T.measured a b) (fun _ _ _ => mul_one _)⟩

end Channel
end BerryTabor.Canonical.Unity
