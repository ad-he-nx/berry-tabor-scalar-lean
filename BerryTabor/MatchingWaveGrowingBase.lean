module

public import BerryTabor.MatchingWaveGrowingTail
public import BerryTabor.MatchingWaveRelativeInverse

@[expose] public section


/-!
# Maximal-domain operator associated with an elliptic symbol

The full operator uses a bounded relative perturbation of a possibly
unbounded diagonal. Its matrix entries are exactly the unnormalized
Weyl coefficients for small h.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open MeasureTheory Set Probe Filter Topology Symbol
open Rare.Box (Point)
open IntegralActions (Space coord lattice)
open Compactification

variable {d : ℕ} {a b : ℝ} {f : Point d → ℝ} {W : Set (Point d)}

namespace GrowingLower

variable (A : GrowingLower f) (θ : Offset d)

def full (h : ℝ) : State d →ₗ.[ℂ] State d :=
  relativeSum (basis Unit (lattice d)) (f ∘ location θ h) A.c (A.coupling θ h)

def withTail (R : ℝ → Operator d) (h : ℝ) : State d →ₗ.[ℂ] State d :=
  (R h).toLinearMap +ᵥ A.full θ h

variable {h : ℝ}

theorem relative_entry (i : ℕ) (n k : lattice d) :
    ((f (location θ h ((),n)) + A.c : ℝ) : ℂ) * A.relative i h () (mid θ h k () n) k =
      A.a i () (mid θ h k () n) k := by
  let t := f (location θ h ((),n)) + A.c
  have hp : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (A.pos _)).ne'
  have he : coord d (mid θ h k () n - (h/2) • (k:Space d)) = location θ h ((),n) := by
    rw [mid,add_sub_cancel_right]
    rfl
  rw [relative,he,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (t : ℂ) * (↑(t⁻¹) * _) = _
  rw [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem coupling_entry (hh : |h| ≤ 1) (n k : lattice d) :
    ((f (location θ h ((),n)) + A.c : ℝ) : ℂ) *
      inner ℂ (e () (n+k)) ((A.coupling θ h) (e () n)) =
      ∑ i ∈ Finset.Ico 1 (order d), (h:ℂ)^i * A.a i () (mid θ h k () n) k := by
  rw [coupling,sum_apply,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    (A.controlled hh i).entry θ h]
  change _ * (((h^i : ℝ):ℂ) * _) = _
  erw [Complex.ofReal_pow,mul_left_comm,A.relative_entry θ]

theorem balanced (hh : |h| ≤ 1) :
    Balanced (basis Unit (lattice d)) (f ∘ location θ h) A.c (A.coupling θ h) := by
  rintro ⟨⟨⟩,w⟩ ⟨⟨⟩,n⟩
  let k := w-n
  have he : n+k = w := add_sub_cancel _ _
  change ((f (location θ h ((),n)) + A.c : ℝ) : ℂ) *
      inner ℂ (e () w) ((A.coupling θ h) (e () n)) =
    ((f (location θ h ((),w)) + A.c : ℝ) : ℂ) *
      inner ℂ ((A.coupling θ h) (e () w)) (e () n)
  have hr := congrArg (starRingEnd ℂ) (A.coupling_entry θ hh (n+k) (-k))
  rw [map_mul,Complex.conj_ofReal,add_neg_cancel_right,inner_conj_symm,map_sum] at hr
  rw [← he,A.coupling_entry θ hh,hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,Complex.conj_ofReal,mid_neg]
  exact congrArg ((h:ℂ)^i * ·) (congrFun (congrFun (congrFun
    (A.hermitian i) ()) (mid θ h k () n)) k).symm

theorem short_agree (hh : |h| ≤ 1) {m : ℕ} {n : lattice d}
    (hn : ‖location θ h ((),n)‖ ≤ m) (i : ℕ) :
    short θ h ((A.cut m).a i) (e () n) =
      ((f (location θ h ((),n)) + A.c : ℝ) : ℂ) • short θ h (A.relative i h) (e () n) := by
  apply Matching.coeff_ext (basis Unit (lattice d))
  rintro ⟨⟨⟩,w⟩
  let k := w-n
  have he : n+k = w := add_sub_cancel _ _
  change inner ℂ (e () w) _ = inner ℂ (e () w) _
  rw [← he,inner_smul_right,short,short,(((A.cut m).nice i).controlled.retain h).entry θ h,
    ((A.controlled hh i).retain h).entry θ h,retain,retain]
  split_ifs with hk
  · change mask (lift (χ m)) (A.a i) () (mid θ h k () n) k = _
    rw [mask,mask_one θ hn hk,one_smul,A.relative_entry θ]
  rw [mul_zero]

theorem shortCoupling_agree (hh : |h| ≤ 1) {m : ℕ} {n : Index d}
    (hn : ‖location θ h n‖ ≤ m) {L : Operator d}
    (hl : WeightInverse (basis Unit (lattice d)) (f ∘ location θ h) A.c L) :
    ((A.cut m).shortCoupling θ h * L) (basis Unit (lattice d) n) =
      A.shortCoupling θ h (basis Unit (lattice d) n) := by
  let t := f (location θ h n) + A.c
  have hp : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (A.pos _)).ne'
  apply smul_right_injective _ hp
  change (t:ℂ) • ((A.cut m).shortCoupling θ h (L _)) = (t:ℂ) • A.shortCoupling θ h _
  have hx : (t:ℂ) • L (basis Unit (lattice d) n) = _ := hl.basis n
  rw [← map_smul,hx]
  rcases n with ⟨⟨⟩,n⟩
  rw [Lower.shortCoupling,shortCoupling,sum_apply,sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,smul_apply,smul_comm (t:ℂ)]
  exact congrArg (h^i • ·) (A.short_agree θ hh hn i)

end GrowingLower

def GrowingStatistics (V : PhaseWindow volume f a b)
    (hν : V.band.ν ≪ volume) (P : ℝ → State d →ₗ.[ℂ] State d) : Prop :=
  (∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (P h) ∧ Nonempty (DiscreteBasis (P h))) ∧
  (∃ X : ℝ → Spectrum, ∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (X h)) ∧
  ∀ Y : ℝ → Spectrum, (∀ᶠ h : ℝ in 𝓝[>] 0, Enumerates (P h) (Icc a b) (Y h)) →
      Tendsto (fun h => V.absoluteLaw hν (Y h) (h^d))
        (𝓝[>] (0:ℝ)) (𝓝 Poisson.unitLaw)

def GrowingLimit (A : GrowingLower f) (W : Set (Point d)) :=
  (∀ t, Bornology.IsBounded (f ⁻¹' Iic t)) → ∀ a b (V : PhaseWindow volume f a b),
    f ⁻¹' Icc a b ⊆ W → ∃ hν : V.band.ν ≪ volume, ∀ θ : Offset d,
      GrowingStatistics V hν (A.full θ) ∧
      ∀ R : ℝ → Operator d, (∀ h, IsSelfAdjoint (R h)) →
        Tendsto (fun h => ‖R h‖ / h^d) (𝓝[>] (0:ℝ)) (𝓝 0) →
          GrowingStatistics V hν (A.withTail θ R)

end BerryTabor.Toroidal.RapidModes
