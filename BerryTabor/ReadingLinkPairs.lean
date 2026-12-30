module

public import BerryTabor.ReadingLinkBase
public import BerryTabor.LocalSymbolReadout

@[expose] public section


/-! # All inserted amplitudes have the same pair geometry -/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal
open scoped ContDiff

variable {d n : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {B : Cross.Partition m J d X} {θ : Offset d}
    {D : Set (E d)} {tube : Set (E d) → Set X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

set_option maxHeartbeats 900000 in
theorem Atom.Geometry.allPairs {p : Fin n → Atom B P D tube}
    (h : Atom.Geometry p θ) (N : ℕ) : Readout.AllPairs p θ N := by
  intro c e j i k
  let U := ((p i).changeColumn (c i)).restrict ∅ (empty_subset _) isCompact_empty
  let V := ((p k).changeColumn (e k)).restrict ∅ (empty_subset _) isCompact_empty
  let g := (h j i k).some
  exact Piece.geometric_pair U V j (θ := θ)
    ⟨g.chart,g.covers,g.F,g.smooth,g.agrees,g.S,g.aligned_left,g.aligned_right,g.joined⟩

end BerryTabor.Canonical.Transport
