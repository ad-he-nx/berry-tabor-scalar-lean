module

public import BerryTabor.RareNonstationaryGraph
public import BerryTabor.RarePolarDisjoint

@[expose] public section


/-!
# Scalar products of two graph kernels

The local overlap is a sum of ordinary oscillatory integrals. Scalar
prefactors may grow at any fixed polynomial rate. The phase and
amplitude parameters can include the two changing actions as well
as h itself. The decay of the mixed matrix elements is derived.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace BerryTabor.Nonstationary
open Symbol IntegralActions Toroidal UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {X : Type*} {S T : Set X} {d : ℕ}

structure Piece (d : ℕ) {X : Type*} (S T : Set X) where
  kernel : Interaction S T
  parameters : ℝ → Label d → Label d → kernel.Z
  scalar : ℝ → Label d → Label d → ℂ
  loss : ℕ
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ z w, ‖scalar h z w‖ * h^loss ≤ C

def Piece.value (P : Piece d S T) (h : ℝ) (z w : Label d) :=
  let u := P.parameters h z w
  P.scalar h z w * osc volume (P.kernel.phase u) (P.kernel.amplitude u) h

theorem Piece.decay (P : Piece d S T) (hd : Disjoint S T) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ z w, ‖P.value h z w‖ ≤ B*h^N := by
  obtain ⟨C,hC,hc⟩ := P.bounded
  obtain ⟨B,hB,hb⟩ := P.kernel.uniform_decay hd (P.loss+N)
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with h hc (hp : 0 < h)
  intro z w
  dsimp only [value]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hb _ h hp) (norm_nonneg _)).trans ?_
  rw [pow_add]
  calc
    _ = (‖P.scalar h z w‖*h^P.loss) * B * h^N := by ring
    _ ≤ _ := by gcongr; exact hc z w

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {θ η : Offset d} {A L : Polar.Map (Angular.Physical d) Y} {D E : Set (Space d)}

def Overlap (θ η : Offset d) (A L : Polar.Map (Angular.Physical d) Y)
    (D E : Set (Space d)) (S T : Set X) : Prop :=
  ∃ (m : ℕ) (p : Fin m → Piece d S T),
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w,
      Polar.actionPoint θ h z ∈ D → Polar.actionPoint η h w ∈ E →
      inner ℂ (A h (mFourierLp 2 z)) (L h (mFourierLp 2 w)) = ∑ i, (p i).value h z w

theorem Overlap.separated (hh : Overlap θ η A L D E S T) (hd : Disjoint S T) :
    Polar.Separated θ η A L D E := by
  obtain ⟨m,p,hp⟩ := hh
  choose B hB hb using fun i => (p i).decay hd (d+(d+1))
  refine ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hB i,?_⟩
  filter_upwards [hp,eventually_all.mpr hb] with h hp hb
  intro z w hz hw
  rw [hp z w hz hw,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i z w)

end BerryTabor.Nonstationary
