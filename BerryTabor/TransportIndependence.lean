module

public import BerryTabor.TransportIntegrated
public import BerryTabor.TransportUnit

@[expose] public section


/-! # Independence of cutoffs and the Gram normalization -/
noncomputable section
namespace BerryTabor.Canonical.Transport.IntegralTest
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open IntegralActions Polar
open Rare.Box (Label)

variable {d n N : ℕ} {M : Type} [MeasurableSpace M] {m : Measure M}
    {θ : Offset d}
    {A L : Polar.Map (Angular.Physical d) (Lp ℂ 2 m)}

theorem independent (T U : IntegralTest N θ A L) (hA : Limited θ A) (hL : Limited θ L) :
    T.symbol = U.symbol :=
  (T.mixed hA hL).rep.unique (U.mixed hA hL).rep

theorem unit_of_partition (T : IntegralTest N θ A A) (hN : 0 < N) (x : E d)
    (o : Fin T.count → Rare.Box.Point d) (v : Fin T.count → C(Angular.Angle d,ℂ))
    (hv : ∀ i t, (T.parts i).result.b ((0,x,x),t) =
      (FourierLocal.cell (o i)).indicator ((v i) ∘ FourierLocal.torus) t)
    (hone : ∀ t, ∑ i, v i t = 1) :
    T.symbol 0 () x = Angular.modes (1 : Space d → Angular.Angle d → ℝ) () x := by
  rw [symbol,truncate,ite_eq_left hN]
  exact AngularOutput.unit (fun i => (T.parts i).result) x o v hv hone

end BerryTabor.Canonical.Transport.IntegralTest
