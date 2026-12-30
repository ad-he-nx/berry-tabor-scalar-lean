module

public import BerryTabor.ConcentrationClassicalSeries

@[expose] public section


/-!
# Weyl operators for real angular symbol expansions

The physical operator is identified intrinsically by its action on
Fourier characters. The formula uses the Fourier integral of the actual
symbol at the actual value of h.
-/

noncomputable section

namespace BerryTabor.Toroidal.Angular.Prescription

open UnitAddTorus Filter MeasureTheory Set Topology IntegralActions Symbol Probe
open Rare.Box (Point Label)
open RapidModes (GrowingLower Controlled)
open SmoothLower (Weight Wave)
open scoped ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


open Matching (TorusSpace)

variable {d k : ℕ} {H : Batch.FunctionSpace d}

/-- Real angular perturbation of a principal Hamiltonian. This formula
contains the entire perturbation, including its powers of h. -/
def Weyl (H : Batch.FunctionSpace d) (p : AngularFamily d) (θ : Offset d)
    (h : ℝ) (P : Wave d) : Prop :=
  IsSelfAdjoint P ∧ ∀ z : Label d, ∃ hz : mFourierLp 2 z ∈ P.domain, ∀ w : Label d,
    inner ℂ (mFourierLp 2 (z+w)) (P ⟨_,hz⟩) =
      (if w = 0 then (H.val (location θ h ((),integerAction d z)) : ℂ) else 0) +
      mFourierCoeff (fun t =>
        (p h (mid θ h (integerAction d w) () (integerAction d z)) t : ℂ)) w

variable (A : Prescription d k) (W : Weight H) (hg : A.Growth W)
    (r : AngularFamily d) (θ : Offset d) (h : ℝ)

def operator : State d →ₗ.[ℂ] State d :=
  relativeSum (basis Unit (lattice d)) (H.val ∘ location θ h) W.c (A.expansion W hg r θ h)

def physical : Wave d :=
  transport (torusUnitary d) (A.operator W hg r θ h)

theorem physical_dom (z : Label d) :
    UnitAddTorus.mFourierLp 2 z ∈ (A.physical W hg r θ h).domain := by
  rw [physical,transport_dom,torusUnitary_mode]
  exact Matching.multiplier_dom _ _ ((),integerAction d z)

theorem physical_basis (z : Label d) :
    torusUnitary d (A.physical W hg r θ h ⟨_,A.physical_dom W hg r θ h z⟩) =
      (H.val (location θ h ((),integerAction d z)) : ℂ) • e () (integerAction d z) +
        ((H.val (location θ h ((),integerAction d z)) + W.c : ℝ):ℂ) • A.expansion W hg r θ h (e () (integerAction d z)) := by
  let i : Index d := ((),integerAction d z)
  have hi : basis Unit (lattice d) i ∈ (A.operator W hg r θ h).domain :=
    Matching.multiplier_dom _ _ i
  exact (transport_apply_of_eq (torusUnitary d) (A.operator W hg r θ h) ⟨_,A.physical_dom W hg r θ h z⟩
    ⟨_,hi⟩ (torusUnitary_mode d z)).trans (relative_basis _ _ _ _ i)

theorem classical_entry (hr : ErrorBounds W r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z w : Label d,
    inner ℂ (mFourierLp 2 (z+w))
      (A.physical W hg r θ h ⟨_,A.physical_dom W hg r θ h z⟩) =
      (if w = 0 then (H.val (location θ h ((),integerAction d z)) : ℂ) else 0) +
      mFourierCoeff (fun t =>
        (A.amplitude H r h (mid θ h (integerAction d w) () (integerAction d z)) t : ℂ)) w := by
  filter_upwards [A.expansion_entry hg hr θ] with h hh
  intro z w
  rw [← (torusUnitary d).inner_map_map,torusUnitary_mode,A.physical_basis,
    inner_add_right,diagonal_entry,integerAction_add,inner_smul_right,hh,
    modes_apply,label_integerAction]

variable {θ h} {p : AngularFamily d} {P Q : Wave d}

theorem Weyl.agree (hp : Weyl H p θ h P) (hq : Weyl H p θ h Q)
    (z : Label d) (h₁ : mFourierLp 2 z ∈ P.domain) (h₂ : mFourierLp 2 z ∈ Q.domain) :
    P ⟨_,h₁⟩ = Q ⟨_,h₂⟩ := by
  apply Matching.coeff_ext (physicalBasis d)
  rintro ⟨⟨⟩,q⟩
  obtain ⟨w,rfl⟩ := (integerAction d).surjective q
  rw [physicalBasis_apply]
  have he := ((hp.2 z).choose_spec (w-z)).trans ((hq.2 z).choose_spec (w-z)).symm
  rw [add_sub_cancel] at he
  exact he

theorem unique (hs : Weyl H p θ h (A.physical W hg r θ h)) (hp : Weyl H p θ h P) :
    P = A.physical W hg r θ h := by
  refine transport_relative_unique (basis Unit (lattice d)) (H.val ∘ location θ h) W.c
    (A.expansion W hg r θ h) (torusUnitary d) hs.1 P hp.1 ?_
  rintro ⟨⟨⟩,q⟩
  obtain ⟨z,rfl⟩ := (integerAction d).surjective q
  obtain ⟨hz,_⟩ := hp.2 z
  exact ⟨⟨_,hz⟩,torusUnitary_mode d z,(congrArg (torusUnitary d)
    (hp.agree hs z hz (A.physical_dom W hg r θ h z))).trans (A.physical_basis W hg r θ h z)⟩

end BerryTabor.Toroidal.Angular.Prescription
