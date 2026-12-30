module

public import BerryTabor.CanonicalCrossKernel
public import BerryTabor.CanonicalCrossPair

@[expose] public section


/-! # Disjoint-tube comparison from the Euclidean canonical operators

There is no isolation or stationary-phase assumption on the phase difference.
The theorem constructs the integral representation first. The existing
nonstationary estimates then apply to disjoint tubes.
-/
noncomputable section
namespace BerryTabor.Canonical.Cross
open Set Stationary MeasureTheory Filter Topology Toroidal UnitAddTorus
open Rare.Box (Label)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {L R : Set (E d)} {X : Type*} {S T : Set X}
    {q p q' p' : E d × E d → E d} {r r' : E d × E d} {t s : ℝ}
    {G : Patch q p r t} {H : Patch q' p' r' s}
    {W : Window G} {U : Window H} {physical : E d × E d → X}

theorem piece_eq (A : W.Column) (B : U.Column) (θ η : Offset d)
    (hL : IsCompact L) (hR : IsCompact R) (nL : L.Nonempty) (nR : R.Nonempty)
    (hl : InTube physical G L S) (hr : InTube physical H R T)
    {h : ℝ} (hh : 0 < h) (z w : Label d)
    (hz : Polar.actionPoint θ h z ∈ L) (hw : Polar.actionPoint η h w ∈ R) :
    inner ℂ (A.A θ h (mFourierLp 2 z)) (B.A η h (mFourierLp 2 w)) =
      (piece A B θ η hL hR nL nR hl hr).value h z w := by
  let u : Params L R := (h,pick (Polar.actionPoint θ h z) nL,pick (Polar.actionPoint η h w) nR)
  have he := vector_pair (split d) (split_volume d) G.smooth H.smooth
    A.smooth A.compact B.smooth B.compact t s u
  have ha : u.2.1.val = Polar.actionPoint θ h z := pick_eq _ nL hz
  have hb : u.2.2.val = Polar.actionPoint η h w := pick_eq _ nR hw
  rw [ha,hb] at he
  rw [Window.Column.A,Window.Column.A,operator_column _ _ _ _ _ hh,
    operator_column _ _ _ _ _ hh]
  exact he

theorem overlap (A : W.Column) (B : U.Column) (θ η : Offset d)
    (hL : IsCompact L) (hR : IsCompact R)
    (hl : InTube physical G L S) (hr : InTube physical H R T) :
    Nonstationary.Overlap θ η (A.A θ) (B.A η) L R S T := by
  by_cases hn : L.Nonempty ∧ R.Nonempty
  · refine ⟨1,fun _ => piece A B θ η hL hR hn.1 hn.2 hl hr,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) z w hz hw
    rw [Fin.sum_univ_one]
    exact piece_eq A B θ η hL hR hn.1 hn.2 hl hr hh z w hz hw
  · exact ⟨0,Fin.elim0,Eventually.of_forall fun _ _ _ hz hw =>
      (hn ⟨⟨_,hz⟩,⟨_,hw⟩⟩).elim⟩

theorem separated (A : W.Column) (B : U.Column) (θ η : Offset d)
    (hL : IsCompact L) (hR : IsCompact R)
    (hl : InTube physical G L S) (hr : InTube physical H R T) (hd : Disjoint S T) :
    Polar.Separated θ η (A.A θ) (B.A η) L R :=
  (overlap A B θ η hL hR hl hr).separated hd

end BerryTabor.Canonical.Cross
