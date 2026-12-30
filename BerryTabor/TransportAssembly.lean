module

public import BerryTabor.TransportDensity
public import BerryTabor.TransportLocalization

@[expose] public section


/-! # Localization from independent physical source charts

The chart test below lives on the original configuration space.  It
does not impose a separate representation in every measuring chart.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {μ : Measure M}
    [Fintype J] {L : Set (E d)} {S : Set X} {θ : Offset d}
    {P : Cross.Partition μ J d X}
    {A : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)}

structure Piece (P : Cross.Partition μ J d X) (L : Set (E d)) (S : Set X) where
  U : Source μ d X
  move : ∀ j, U.Transition (P.chart j) (P.physical j)
  patch : Cross.LocalColumn U.physical L S

namespace Piece
variable (B : Piece P L S)

def insert (θ : Offset d) : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ) :=
  fun h => B.U.insert.comp (B.patch.C.A θ h)

def measured (j : J) : Packet (P.physical j) L S :=
  let τ := B.move j
  pull B.patch.C τ.smooth τ.regular τ.compact τ.compatible B.patch.tube

theorem measure (j : J) {h : ℝ} (hh : 0 < h) (z : Label d) :
    (P.chart j).channel (B.insert θ h (mFourierLp 2 z)) =
      (B.measured j).col h (Polar.actionPoint θ h z) := by
  rw [insert,ContinuousLinearMap.comp_apply,Window.Column.A,operator_column _ _ _ _ _ hh]
  exact (B.move j).column B.patch.C B.patch.tube _ _

end Piece

/-- Only one expansion is required, in source coordinates, up to a finite
    power in the physical norm on the active modes. -/
def FiniteModel (P : Cross.Partition μ J d X) (θ : Offset d)
    (A : Polar.Map (Angular.Physical d) (Lp ℂ 2 μ)) (L : Set (E d)) (S : Set X) (N : ℕ) :=
  ∃ (n : ℕ) (p : Fin n → Piece P L S) (C : ℝ), 0 ≤ C ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d, Polar.actionPoint θ h z ∈ L →
      ‖A h (mFourierLp 2 z) - (∑ i, (p i).insert θ) h (mFourierLp 2 z)‖ ≤ C*h^N

theorem FiniteModel.localize (hA : FiniteModel P θ A L S N) : Local P θ A L S N := by
  obtain ⟨n,p,C,hC,hp⟩ := hA
  intro j
  refine ⟨n,fun i => (p i).measured j,‖(P.chart j).channel‖ * C,by positivity,?_⟩
  filter_upwards [hp,self_mem_nhdsWithin] with h hh (hpos : 0 < h) z hz
  have he := (P.chart j).channel.le_of_opNorm_le_of_le
    (le_refl _) (hh z hz)
  rw [map_sub] at he
  simp only [Finset.sum_apply,sum_apply,map_sum,Piece.measure _ _ hpos] at he
  exact he.trans_eq (mul_assoc _ _ _).symm

theorem FiniteModel.exact_sum (p : Fin n → Piece P L S) (θ : Offset d) (N : ℕ) :
    FiniteModel P θ (∑ i, (p i).insert θ) L S N :=
  ⟨n,p,0,le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩

end BerryTabor.Canonical.Transport
