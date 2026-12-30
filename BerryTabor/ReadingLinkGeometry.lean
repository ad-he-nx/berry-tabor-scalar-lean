module

public import BerryTabor.ReadingLinkModel
public import BerryTabor.ReadingLinkTest

@[expose] public section


/-!
# Geometry of two source pieces in a common measuring chart

The hypotheses refer only to the base coordinate maps, the measuring
cutoffs, the canonical patches and their action primitives. They do
not depend on the amplitudes inserted on either patch.
-/
noncomputable section
namespace BerryTabor.Canonical.Transport
open Stationary MeasureTheory Set Topology Filter Cross Toroidal
open scoped ContDiff

variable {d n N : ℕ} {X M J : Type} [MeasurableSpace M] {m : Measure M}
    [Fintype J] {L R : Set (E d)} {Y Z : Set X}
    {B : Cross.Partition m J d X} {θ : Offset d}

namespace Piece
variable (U : Piece B L Y) (V : Piece B R Z) (j : J)

def common : Set (E d) := tsupport (U.move j).c ∩ tsupport (V.move j).c

structure Geometry (θ : Offset d) where
  chart : Fiber.Chart (Integral.physicalMap (U.move j).f)
  covers : ∀ l, ∀ x ∈ U.common V j, (l,x) ∈ chart.domain
  F : E d → E d
  smooth : ContDiff ℝ ∞ F
  agrees : ∀ x ∈ U.common V j, (V.move j).f x = F ((U.move j).f x)
  S : E d × E d → ℝ
  aligned_left : Deck.Aligned U.patch.G S
  aligned_right : Deck.Aligned V.patch.G S
  joined : Integral.Joined U.patch.G V.patch.G F θ S

theorem measured_cutoff {w} (hw : w ∈ tsupport (U.measured j).a) :
    w.2.1 ∈ tsupport (U.move j).c := by
  exact (amplitude_support (a := U.patch.C.a) (c := (U.move j).c)
    (U.move j).smooth.continuous hw).1

def measuredAmplitude := Integral.product (U.measured j).a (V.measured j).a
    (U.measured j).t (V.measured j).t

theorem common_support {u} (hu : u ∈ tsupport (U.measuredAmplitude V j)) :
    u.2.2.1 ∈ U.common V j := by
  obtain ⟨hl,hr⟩ := Integral.product_supported hu
  exact ⟨U.measured_cutoff j hl,V.measured_cutoff j hr⟩

set_option maxHeartbeats 700000 in
theorem geometric_pair (h : U.Geometry V j θ) :
    ∃ K : Integral.Localized θ, ∀ h : ℝ, 0 < h → ∀ I I' : E d,
      inner ℂ ((U.measured j).col h I) ((V.measured j).col h I') =
        Integral.value K.φ K.a h I I' := by
  refine Integral.localized_packet (U.measured j) (V.measured j) h.chart (U.move j).smooth
    (V.move j).smooth h.smooth h.aligned_left h.aligned_right h.joined rfl rfl
    (Integral.onPatch_moved U.patch.C (U.move j).smooth.continuous (U.move j).c)
    (Integral.onPatch_moved V.patch.C (V.move j).smooth.continuous (V.move j).c) ?_
    (fun u hu => h.agrees _ (U.common_support V j hu))
  have hk : HasCompactSupport (U.measuredAmplitude V j) :=
    Integral.product_compact (U.measured j).compact (V.measured j).compact _ _
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Integral.support_reorder hk Integral.arranged_smooth.continuous
    (g := Integral.restore) (fun _ => rfl) hw
  exact h.covers _ _ (U.common_support V j hu)

end Piece

variable {D : Set (E d)} {tube : Set (E d) → Set X}
    {P : ℝ → Lp ℂ 2 m →ₗ.[ℂ] Lp ℂ 2 m}

def Atom.Geometry (p : Fin n → Atom B P D tube) (θ : Offset d) : Prop :=
  ∀ j i k, Nonempty (((p i).restrict ∅ (empty_subset _) isCompact_empty).Geometry
    ((p k).restrict ∅ (empty_subset _) isCompact_empty) j θ)

theorem Atom.geometric_atoms (p : Fin n → Atom B P D tube) (h : Atom.Geometry p θ) (N : ℕ) :
    (Readout.atoms B p θ N).Recharted (Readout.atoms B p θ N) := by
  intro j i k
  exact Piece.geometric_pair _ _ _ (h j i k).some

end BerryTabor.Canonical.Transport
