module

public import BerryTabor.RarePhaseOperator

@[expose] public section


/-!
# Graph pieces under localization and right factors

Admissibility refers only to the original phase and arbitrary smooth
amplitudes supported inside its chart. The amplitudes representing
the preliminary quantizer and its image under the operator may extend
outside the action collar.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.PhaseShift
open Symbol IntegralActions Toroidal
open Nonstationary (Variables)
open RapidModes (TestCut)
open Angular (actionOperator)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {d : ℕ} {D : Set (Space d)} {θ : Offset d}
    {ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)}

namespace Patch
variable (C : Patch Y d) {a : Arg (Variables C.n) d → ℂ}

structure CompactPiece (a : Arg (Variables C.n) d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  passive : ∃ S ⊆ C.O, IsCompact S ∧ ∀ p, p.2.1 ∉ S → a p = 0

def Admits (D : Set (Space d)) (θ : Offset d)
    (ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)) : Prop :=
  ∀ T a, C.CompactPiece a →
    (∃ S ⊆ D, IsCompact S ∧ ∀ p : Arg (Variables C.n) d, p.2.2 ∉ S → a p = 0) →
      C.Column θ a T → T ∈ ops

omit [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] in
theorem shiftCompact (ha : C.CompactPiece a) (b : Polar.Factor D) :
    C.CompactPiece (shifted C.phase a b) := by
  obtain ⟨S,hS,hc,h⟩ := ha.passive
  refine ⟨(summand_fast C.smooth ha.smooth ha.compact b).tsum,
    shifted_compact ha.compact _ b,S,hS,hc,fun p hp => ?_⟩
  refine (tsum_congr (g := fun _ => 0) fun k => ?_).trans tsum_zero
  rw [summand,h (source (slide k p)) hp,zero_mul,mul_zero]

omit [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] in
theorem cutCompact (ha : C.CompactPiece a) (c : TestCut D) :
    C.CompactPiece (C.localized c a) := by
  obtain ⟨S,hS,hc,h⟩ := ha.passive
  have hh : ContDiff ℝ ∞ (fun p : Arg (Variables C.n) d => (c.χ p.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (c.smooth.comp (contDiff_snd.comp contDiff_snd))
  exact ⟨hh.mul ha.smooth,ha.compact.mul_left,S,hS,hc,fun p hp => by
    rw [localized,h p hp,mul_zero]⟩

theorem member {T : Polar.Map (Angular.Physical d) Y}
    (ht : C.Column θ a T) (ha : C.CompactPiece a) (had : C.Admits D θ ops)
    (c : TestCut D) : Polar.after T (actionOperator θ c) ∈ ops := by
  refine had _ _ (C.cutCompact ha c) ⟨_,c.inside,c.compact,fun p hp => ?_⟩ (C.cut ht c)
  rw [localized,image_eq_zero_of_notMem_tsupport hp,Complex.ofReal_zero,zero_mul]

end Patch

structure Piece (D : Set (Space d)) (θ : Offset d)
    (ops : Submodule ℂ (Polar.Map (Angular.Physical d) Y)) where
  C : Patch Y d
  admissible : C.Admits D θ ops
  a : Arg (Variables C.n) d → ℂ
  supported : C.CompactPiece a
  T : Polar.Map (Angular.Physical d) Y
  column : C.Column θ a T

theorem Piece.cut (P : Piece D θ ops) (c : TestCut D) :
    Polar.after P.T (actionOperator θ c) ∈ ops :=
  P.C.member P.column P.supported P.admissible c

theorem Piece.lift (P : Piece D θ ops) (b : Polar.Factor D) (c : TestCut D) :
    Polar.after (b.lift θ P.T) (actionOperator θ c) ∈ ops :=
  P.C.member (P.C.lift P.column P.supported.smooth P.supported.compact b)
    (P.C.shiftCompact P.supported b) P.admissible c

end BerryTabor.PhaseShift
