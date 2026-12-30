module

public import BerryTabor.ConcentrationTaylorQuant

@[expose] public section


/-!
# Weyl operator of a smooth real angular prescription

This is the actual full operator on L² of the flat torus, with no Taylor
truncation in h and no Fourier truncation in the angle.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open Matching (TorusSpace)
open scoped ContDiff Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d k : ℕ} (A : SmoothLower d k) (H : Batch.FunctionSpace d) (hb : A.Bounds H)
    (θ : Offset d) (h : ℝ)

def full : State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (H.val ∘ location θ h) (A.coupling H θ h)

def withTail (θ : Offset d) (R : ℝ → Operator d) (h : ℝ) :
    State d →ₗ.[ℂ] State d :=
  perturbed (basis Unit (lattice d)) (H.val ∘ location θ h) (A.coupling H θ h + R h)

include hb in
theorem coupling_sa : IsSelfAdjoint (A.coupling H θ h) := by
  change star (A.coupling H θ h) = _
  erw [coupling,RCLike.real_smul_eq_coe_smul (K := ℂ) h (quant θ h (modes (A.eval H 0 h))),
    star_smul,(A.controlled H hb 0 h).adjoint θ h,Angular.hermitian]
  simp

/-- The physical operator on Haar L², with the flat twist incorporated
in the shifted actions. -/
def physical : TorusSpace (Fin d) →ₗ.[ℂ] TorusSpace (Fin d) :=
  transport (torusUnitary d) (A.full H θ h)

include hb in
theorem physical_sa : IsSelfAdjoint (A.physical H θ h) :=
  transport_sa _ (perturbed_selfAdjoint _ _ (A.coupling_sa H hb θ h))

theorem physical_enumerates (I : Set ℝ) (X : Spectrum) :
    Enumerates (A.physical H θ h) I X ↔ Enumerates (A.full H θ h) I X :=
  transport_enumerates _ _ _ _

theorem physical_dom (z : Label d) :
    UnitAddTorus.mFourierLp 2 z ∈ (A.physical H θ h).domain := by
  rw [physical,transport_dom,torusUnitary_mode]
  exact Matching.multiplier_dom _ _ ((),integerAction d z)

theorem physical_basis (z : Label d) :
    torusUnitary d (A.physical H θ h ⟨_,A.physical_dom H θ h z⟩) =
      (H.val (location θ h ((),integerAction d z)) : ℂ) • e () (integerAction d z) +
        A.coupling H θ h (e () (integerAction d z)) := by
  let i : Index d := ((),integerAction d z)
  have hi : basis Unit (lattice d) i ∈ (A.full H θ h).domain :=
    Matching.multiplier_dom _ _ i
  exact (transport_apply_of_eq (torusUnitary d) (A.full H θ h) ⟨_,A.physical_dom H θ h z⟩
    ⟨_,hi⟩ (torusUnitary_mode d z)).trans (perturbed_basis _ _ i)

include hb in
theorem coupling_entry (n q : lattice d) :
    inner ℂ (e () (n+q)) ((A.coupling H θ h) (e () n)) =
      (h:ℂ) * mFourierCoeff
        (fun t => (A.val h (jet k (lift H.val) () (mid θ h q () n)) t : ℂ)) (label q) := by
  rw [coupling,smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    (A.controlled H hb 0 h).entry θ h,modes_apply]
  simp [eval,rate]

include hb in
/-- Exact, untruncated Weyl midpoint formula. -/
theorem physical_entry (z w : Label d) :
    inner ℂ (mFourierLp 2 (z+w)) (A.physical H θ h ⟨_,A.physical_dom H θ h z⟩) =
      (if w = 0 then (H.val (location θ h ((),integerAction d z)) : ℂ) else 0) +
      (h:ℂ) * mFourierCoeff (fun t =>
        (A.val h (jet k (lift H.val) () (mid θ h (integerAction d w) () (integerAction d z)))
          t : ℂ)) w := by
  rw [← (torusUnitary d).inner_map_map,torusUnitary_mode,A.physical_basis,
    inner_add_right,diagonal_entry,integerAction_add,A.coupling_entry H hb,label_integerAction]

end BerryTabor.Toroidal.Angular.SmoothLower
