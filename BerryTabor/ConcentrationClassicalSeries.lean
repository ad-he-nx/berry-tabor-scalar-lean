module

public import BerryTabor.ConcentrationClassicalTail

@[expose] public section


/-!
# The angular Weyl symbol of a classical expansion

The real lower symbol contains the factor h. Only angular Fourier
coefficients of the actual symbol occur in the matrix formula.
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


variable {d k : ℕ} {H : Batch.FunctionSpace d}

/-- Real lower symbol including the h factors. -/
def amplitude (A : Prescription d k) (H : Batch.FunctionSpace d) (r : AngularFamily d) :
    AngularFamily d :=
  fun h x t => (∑ i ∈ Finset.Ico 1 (order d), h^i * A.eval H i x t) + h^(order d) * r h x t

def ClassicalSymbol (A : Prescription d k) (W : Weight H) (p : AngularFamily d) : Prop :=
  ∃ r : AngularFamily d, ErrorBounds W r ∧ p =ᶠ[𝓝[>] (0:ℝ)] A.amplitude H r

variable (A : Prescription d k) {W : Weight H} {r : AngularFamily d}

private theorem cont {p : Angle d → ℝ} (hs : ContDiff ℝ ∞ (p ∘ project)) :
    Continuous p :=
  ((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
    hs.continuous

theorem amplitude_coeff {h : ℝ} (hs : ∀ x, ContDiff ℝ ∞ (r h x ∘ project))
    (x : Space d) (q : lattice d) :
    modes (A.amplitude H r h) () x q =
      (∑ i ∈ Finset.Ico 1 (order d), (h:ℂ)^i * A.recipe.val (lift H.val) i () x q) +
      (h:ℂ)^(order d) * modes (r h) () x q := by
  let c (t : Angle d) := mFourier (-label q) t
  let F (i : ℕ) (t : Angle d) := (h:ℂ)^i * (c t * A.eval H i x t)
  let G (t : Angle d) := (h:ℂ)^(order d) * (c t * r h x t)
  let S := Finset.Ico 1 (order d)
  have hc : Continuous c := (mFourier _).continuous
  have hf (i : ℕ) (_ : i ∈ S) : Integrable (F i) := by
    have hh : ContDiff ℝ ∞ (A.eval H i x ∘ project) :=
      (A.eval_smooth H i).comp (contDiff_const.prodMk contDiff_id)
    exact (continuous_const.mul (hc.mul (Complex.continuous_ofReal.comp
      (cont hh)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable G := (continuous_const.mul (hc.mul (Complex.continuous_ofReal.comp
      (cont (hs x))))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : modes (A.amplitude H r h) () x q = ∫ t, (∑ i ∈ S, F i t) + G t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [complex,amplitude,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_pow,smul_eq_mul,mul_add,Finset.mul_sum,F,G,S,c]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    exact mul_left_comm _ _ _
  rw [he,integral_add (integrable_finsetSum S hf) hg,integral_finsetSum S hf]
  simp only [A.recipe_apply,modes,coeff,avg,F,G,c,complex,S,smul_eq_mul,integral_const_mul]

theorem error_entry (W : Weight H) (r : AngularFamily d) (θ : Offset d)
    (h : ℝ) (n q : lattice d) :
    ((H.val (location θ h ((),n)) + W.c : ℝ) : ℂ) * relativeError W r h () (mid θ h q () n) q =
      modes (r h) () (mid θ h q () n) q := by
  let t := H.val (location θ h ((),n)) + W.c
  have hp : (t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (W.pos _)).ne'
  have he : coord d (mid θ h q () n - (h/2) • (q:Space d)) = location θ h ((),n) := by
    rw [mid,add_sub_cancel_right]
    rfl
  rw [relativeError,Weight.f,he,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (t : ℂ) * (↑(t⁻¹) * _) = _
  rw [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem expansion_entry (hg : A.Growth W) (hr : ErrorBounds W r) (θ : Offset d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n q : lattice d,
    ((H.val (location θ h ((),n)) + W.c : ℝ) : ℂ) *
      inner ℂ (e () (n+q)) ((A.expansion W hg r θ h) (e () n)) =
      modes (A.amplitude H r h) () (mid θ h q () n) q := by
  filter_upwards [hr.smooth,hr.controlled,RapidModes.GrowingLower.small] with h hs hc hh
  intro n q
  have he := (A.elliptic W hg).coupling_entry θ hh n q
  rw [A.amplitude_coeff hs,expansion,add_apply,inner_add_right,mul_add]
  refine congrArg₂ (· + ·) he ?_
  rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,hc.entry θ h]
  change _ * (((h^(order d) : ℝ):ℂ) * _) = _
  erw [Complex.ofReal_pow,mul_left_comm,error_entry]

theorem balanced (hg : A.Growth W) (hr : ErrorBounds W r) (θ : Offset d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    Balanced (basis Unit (lattice d)) (H.val ∘ location θ h) W.c (A.expansion W hg r θ h) := by
  filter_upwards [A.expansion_entry hg hr θ] with h hh
  rintro ⟨⟨⟩,w⟩ ⟨⟨⟩,n⟩
  let q := w-n
  have he : n+q = w := add_sub_cancel _ _
  change ((H.val (location θ h ((),n)) + W.c : ℝ) : ℂ) *
      inner ℂ (e () w) ((A.expansion W hg r θ h) (e () n)) =
    ((H.val (location θ h ((),w)) + W.c : ℝ) : ℂ) *
      inner ℂ ((A.expansion W hg r θ h) (e () w)) (e () n)
  have hc := congrArg (starRingEnd ℂ) (hh (n+q) (-q))
  rw [map_mul,Complex.conj_ofReal,add_neg_cancel_right,inner_conj_symm] at hc
  rw [← he,hh,hc,mid_neg]
  exact (congrFun (congrFun (congrFun (Angular.hermitian (A.amplitude H r h)) ())
    (mid θ h q () n)) q).symm

end BerryTabor.Toroidal.Angular.Prescription
