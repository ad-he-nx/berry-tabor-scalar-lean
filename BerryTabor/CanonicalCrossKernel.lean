module

public import BerryTabor.CanonicalCrossScale
public import BerryTabor.CanonicalCrossGraph
public import BerryTabor.CanonicalCrossSupport
public import BerryTabor.CanonicalColumns

@[expose] public section


/-! # The nonstationary interaction of two canonical columns

The two phases may have different generating functions and shears. The
readout map puts their common physical coordinates in the same phase space.
-/
noncomputable section
namespace BerryTabor.Canonical.Cross
open Set Stationary MeasureTheory Filter Topology Toroidal
open Rare.Box (Label)

variable {d : ℕ} {L R : Set (E d)} {X : Type*} {S T : Set X}
    {q p q' p' : E d × E d → E d} {r r' : E d × E d} {t s : ℝ}
    {G : Patch q p r t} {H : Patch q' p' r' s}
    {W : Window G} {U : Window H} {physical : E d × E d → X}

/-- Membership in the designated phase tube in a common physical chart. -/
def InTube (physical : E d × E d → X) (G : Patch q p r t) (L : Set (E d)) (S : Set X) :=
  ∀ y ∈ G.D, y.2 ∈ L → physical (q (G.z y),p (G.z y)) ∈ S

def interaction (e : Split d) (A : W.Column) (B : U.Column)
    (hL : IsCompact L) (hR : IsCompact R)
    (hl : InTube physical G L S) (hr : InTube physical H R T) :
    Nonstationary.Interaction S T where
  m := d+(d+d)
  Z := Params L R
  topology := inferInstance
  left := left e G.S t
  right := right e H.S s
  amplitude := amp e A.a B.a
  smooth_left := left_family e G.smooth t
  smooth_right := right_family e H.smooth s
  smooth_amplitude := amp_family e A.smooth B.smooth
  compact := amp_compact e hL hR A.compact B.compact
  leftAux := auxL e
  rightAux := auxR e
  physical v ℓ := physical (readout e v ℓ)
  left_inactive := left_inactive e G
  right_inactive := right_inactive e H
  left_graph u v hv hd := by
    have hu := (amp_tsupport e hv).1
    have hy := W.enlarge.inside _ (A.inside hu)
    rw [left_graph e G u v hy hd]
    exact hl _ hy u.2.1.property
  right_graph u v hv hd := by
    have hu := (amp_tsupport e hv).2
    have hy := U.enlarge.inside _ (B.inside hu)
    rw [right_graph e H u v hy hd]
    exact hr _ hy u.2.2.property

open Classical in
def pick (a : E d) (hL : L.Nonempty) : L :=
  if ha : a ∈ L then ⟨a,ha⟩ else Classical.choice hL.to_subtype

theorem pick_eq (a : E d) (hL : L.Nonempty) (ha : a ∈ L) :
    (pick a hL).val = a := by simp [pick,ha]

def piece (A : W.Column) (B : U.Column) (θ η : Offset d)
    (hL : IsCompact L) (hR : IsCompact R) (nL : L.Nonempty) (nR : R.Nonempty)
    (hl : InTube physical G L S) (hr : InTube physical H R T) :
    Nonstationary.Piece d S T where
  kernel := interaction (split d) A B hL hR hl hr
  parameters h z w := (h,pick (Polar.actionPoint θ h z) nL,pick (Polar.actionPoint η h w) nR)
  scalar h _ _ := weight d t s h
  loss := d
  bounded := by
    refine ⟨(Real.sqrt (t^d))⁻¹ * (Real.sqrt (s^d))⁻¹, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) _ _
    exact (scaling d G.pos H.pos hh).le

end BerryTabor.Canonical.Cross
