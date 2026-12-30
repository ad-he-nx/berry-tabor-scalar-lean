module

public import BerryTabor.ReadingLinkTest
public import BerryTabor.TransportChannelTest
public import BerryTabor.LocalSymbolAction

@[expose] public section


/-!
# One local left action test for each source piece

The measured energy packets are constructed by sending the output
amplitudes through the same coordinate changes as the input amplitudes.
No separate choice for each measuring chart is necessary.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport.Readout
open Stationary MeasureTheory Set Topology Filter Cross Toroidal UnitAddTorus
open Rare.Box (Label)

local instance instLocalSymbolReadoutSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instLocalSymbolReadoutProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {D : Set (E d)} {tube : Set (E d) → Set X}
    {B : Cross.Partition m J d X} {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}
    (p : Fin n → Atom B P D tube) (θ : Offset d)

set_option maxHeartbeats 700000 in
def from_estimate (N : ℕ) (A : Polar.Map (Angular.Physical d) (Lp ℂ 2 m))
    (est : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : Label d,
      ‖A h (mFourierLp 2 z) - (∑ i, (p i).first θ) h (mFourierLp 2 z)‖ ≤ K * h^(N + Polar.loss d)) :
    Readout B θ A N where
  size := n
  support := tube ∅
  packet := (atoms B p θ N).packet
  error := by
    classical
    obtain ⟨K,hK,hr⟩ := est
    let C := ∑ j, ‖(B.chart j).channel‖
    have hc : 0 ≤ C := Finset.sum_nonneg fun j _ => norm_nonneg _
    refine ⟨C*K,mul_nonneg hc hK,?_⟩
    filter_upwards [hr,self_mem_nhdsWithin] with h hh (hp : 0 < h) j z
    have hu : ‖(B.chart j).channel‖ ≤ C :=
      Finset.single_le_sum (f := fun j => ‖(B.chart j).channel‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    have he := (B.chart j).channel.le_of_opNorm_le_of_le hu (hh z)
    have hm (i : Fin n) : (B.chart j).channel ((p i).first θ h (mFourierLp 2 z)) =
        ((atoms B p θ N).packet j i).col h (Polar.actionPoint θ h z) :=
      Piece.measure ((p i).restrict ∅ (empty_subset _) isCompact_empty) j hp z
    change ‖(B.chart j).channel (A h (mFourierLp 2 z) -
      (∑ i, (p i).first θ) h (mFourierLp 2 z))‖ ≤ C * (K * h^(N+Polar.loss d)) at he
    rw [map_sub] at he
    simp only [Finset.sum_apply,sum_apply,map_sum,hm] at he
    exact he.trans_eq (mul_assoc _ _ _).symm

set_option maxHeartbeats 700000 in
def left (N : ℕ) (s : ∀ i, (p i).SymbolAction (N + Polar.loss d)) :
    Readout B θ (∑ i, (p i).second θ) N :=
  from_estimate (fun i => (p i).changeColumn (s i).target) θ N _ (Atom.local_sum p s θ)

/-- A geometric alternative to three separate conditions. It is
independent of the local symbol of the operator. -/
def AllPairs (N : ℕ) : Prop :=
  ∀ c e : ∀ i, (p i).W.Column,
    (atoms B (fun i => (p i).changeColumn (c i)) θ N).Recharted
      (atoms B (fun i => (p i).changeColumn (e i)) θ N)

set_option maxHeartbeats 800000 in
theorem covered (s : ∀ i, (p i).SymbolAction (N + Polar.loss d))
    (h : AllPairs p θ N) :
    (atoms B p θ N).Recharted (atoms B p θ N) ∧
    (atoms B p θ N).Recharted (left p θ N s) ∧
    (left p θ N s).Recharted (left p θ N s) := by
  let c := fun i => (p i).C
  let e := fun i => (s i).target
  exact ⟨h c c,h c e,h e e⟩

end BerryTabor.Canonical.Transport.Readout
