module

public import BerryTabor.ConcentrationGrowthQuant

@[expose] public section


/-!
# Weyl operator with a relatively bounded lower symbol

This is the actual full operator on L² of the flat torus, with no Taylor
truncation in h and no Fourier truncation in the angle.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.SmoothLower.Weight

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open Matching (TorusSpace)
open scoped ContDiff Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d k : ℕ} {H : Batch.FunctionSpace d} (W : Weight H) (A : SmoothLower d k)
    (hb : A.RelativeBounds W) (θ : Offset d) (h : ℝ)

/-- The unbounded perturbation uses the domain of the principal multiplier. -/
def full : State d →ₗ.[ℂ] State d :=
  relativeSum (basis Unit (lattice d)) (H.val ∘ location θ h) W.c (W.coupling A θ h)

def physical : TorusSpace (Fin d) →ₗ.[ℂ] TorusSpace (Fin d) :=
  transport (torusUnitary d) (W.full A θ h)

theorem relative_entry (n q : lattice d) :
    ((H.val (location θ h ((),n)) + W.c : ℝ) : ℂ) * W.relative A h () (mid θ h q () n) q =
      modes (A.eval H 0 h) () (mid θ h q () n) q := by
  let t := H.val (location θ h ((),n)) + W.c
  have hp : (t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (W.pos _)).ne'
  have he : coord d (mid θ h q () n - (h/2) • (q:Space d)) = location θ h ((),n) := by
    rw [mid,add_sub_cancel_right]
    rfl
  rw [relative,f,he,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (t : ℂ) * (↑(t⁻¹) * _) = _
  rw [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
  rfl

include hb in
theorem coupling_entry (hh : |h| ≤ 1) (n q : lattice d) :
    ((H.val (location θ h ((),n)) + W.c : ℝ) : ℂ) *
      inner ℂ (e () (n+q)) ((W.coupling A θ h) (e () n)) =
      (h:ℂ) * modes (A.eval H 0 h) () (mid θ h q () n) q := by
  rw [coupling,smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    (W.controlled A hb hh).entry θ h]
  erw [mul_left_comm,W.relative_entry A θ h]
  rfl

include hb in
theorem balanced (hh : |h| ≤ 1) :
    Balanced (basis Unit (lattice d)) (H.val ∘ location θ h) W.c (W.coupling A θ h) := by
  rintro ⟨⟨⟩,w⟩ ⟨⟨⟩,n⟩
  let q := w-n
  have he : n+q = w := add_sub_cancel _ _
  change ((H.val (location θ h ((),n)) + W.c : ℝ) : ℂ) *
      inner ℂ (e () w) ((W.coupling A θ h) (e () n)) =
    ((H.val (location θ h ((),w)) + W.c : ℝ) : ℂ) *
      inner ℂ ((W.coupling A θ h) (e () w)) (e () n)
  have hr := congrArg (starRingEnd ℂ) (W.coupling_entry A hb θ h hh (n+q) (-q))
  rw [map_mul,Complex.conj_ofReal,add_neg_cancel_right,inner_conj_symm] at hr
  rw [← he,W.coupling_entry A hb θ h hh,hr,map_mul,Complex.conj_ofReal,mid_neg]
  exact congrArg ((h:ℂ) * ·) (congrFun (congrFun (congrFun
    (Angular.hermitian (A.eval H 0 h)) ()) (mid θ h q () n)) q).symm

theorem physical_enumerates (I : Set ℝ) (X : Spectrum) :
    Enumerates (W.physical A θ h) I X ↔ Enumerates (W.full A θ h) I X :=
  transport_enumerates _ _ _ _

theorem physical_dom (z : Label d) :
    UnitAddTorus.mFourierLp 2 z ∈ (W.physical A θ h).domain := by
  rw [physical,transport_dom,torusUnitary_mode]
  exact Matching.multiplier_dom _ _ ((),integerAction d z)

theorem physical_basis (z : Label d) :
    torusUnitary d (W.physical A θ h ⟨_,W.physical_dom A θ h z⟩) =
      (H.val (location θ h ((),integerAction d z)) : ℂ) • e () (integerAction d z) +
        ((H.val (location θ h ((),integerAction d z)) + W.c : ℝ):ℂ) • W.coupling A θ h (e () (integerAction d z)) := by
  let i : Index d := ((),integerAction d z)
  have hi : basis Unit (lattice d) i ∈ (W.full A θ h).domain :=
    Matching.multiplier_dom _ _ i
  exact (transport_apply_of_eq (torusUnitary d) (W.full A θ h) ⟨_,W.physical_dom A θ h z⟩
    ⟨_,hi⟩ (torusUnitary_mode d z)).trans (relative_basis _ _ _ _ i)

include hb in
/-- Exact, untruncated Weyl midpoint formula. -/
theorem physical_entry (hh : |h| ≤ 1) (z w : Label d) :
    inner ℂ (mFourierLp 2 (z+w)) (W.physical A θ h ⟨_,W.physical_dom A θ h z⟩) =
      (if w = 0 then (H.val (location θ h ((),integerAction d z)) : ℂ) else 0) +
      (h:ℂ) * mFourierCoeff (fun t =>
        (A.val h (jet k (lift H.val) () (mid θ h (integerAction d w) () (integerAction d z)))
          t : ℂ)) w := by
  rw [← (torusUnitary d).inner_map_map,torusUnitary_mode,W.physical_basis,
    inner_add_right,diagonal_entry,integerAction_add,inner_smul_right,W.coupling_entry A hb θ h hh,
    modes_apply,label_integerAction]
  simp [eval,rate]

end BerryTabor.Toroidal.Angular.SmoothLower.Weight
