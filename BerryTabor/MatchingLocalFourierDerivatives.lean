module

public import BerryTabor.MatchingLocalFourierScale
public import BerryTabor.MatchingLocalFourierClassical

@[expose] public section


/-!
# Rapid angular bounds for symbols of positive order

Polynomial momentum growth follows from temperateness. Mixed estimates
with one momentum derivative hold at one order lower. Arbitrary angular
derivative bounds give as many summable frequency moments as needed.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}

open IntegralActions (lattice)

variable {p : Point d → ℝ} {C : ℝ} {r : ℕ}

theorem Temperate.growth_bound (hp : Temperate p) :
    ∃ (m : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ ξ, level p m ξ ≤ M := by
  obtain ⟨B,m,hB,he⟩ := hp.growth
  refine ⟨m,B * p 0,mul_nonneg hB (hp.pos 0).le,fun ξ => ?_⟩
  have hu := he 0 ξ
  rw [sub_zero,mul_right_comm] at hu
  simp only [level,decay,damp,one_mul,inv_pow,← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr hu

theorem Temperate.reduced (hp : Temperate p) : Temperate (level p 1) := by
  obtain ⟨B,m,hB,he⟩ := hp.growth
  refine ⟨fun x => mul_pos (hp.pos x) (decay_pos _ _),B,m+1,hB,fun x y => ?_⟩
  have hd : damp 1 y ≤ (1+‖y-x‖) * damp 1 x :=
    damp_shift zero_lt_one le_rfl (norm_nonneg _) (by simp)
  simp only [level,decay,pow_one]
  refine (mul_le_mul (he x y) hd (damp_pos zero_le_one _).le
    (by have := hp.pos x; positivity)).trans_eq ?_
  ring

def majorant (r : ℕ) (C : ℝ) (k : Label d) :=
  max C (C * factor d ^ r) * 2^r * (freq k ^ r)⁻¹

theorem majorant_summable (C : ℝ) (r : ℕ) :
    Summable (fun k : Label d => majorant (decayOrder d + r) C k * freq k ^ r) := by
  let L := decayOrder d + r
  let D := max C (C * factor d ^ L) * 2^L
  have hu : Summable (fun k : Label d => D * (freq k ^ decayOrder d)⁻¹) := by
    apply (Angular.frequencies d).summable_iff.mp
    simp only [Function.comp_def,freq,Equiv.symm_apply_apply]
    exact (RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _)).mul_left _
  exact hu.congr fun k => by
    have := zero_lt_one.trans_le (freq_ge k)
    change _ = D * (freq k ^ (decayOrder d+r))⁻¹ * _
    rw [pow_add]
    field_simp

theorem majorant_nonneg (r : ℕ) (hC : 0 ≤ C) (k : Label d) : 0 ≤ majorant r C k := by
  have hf : 0 ≤ freq k := zero_le_one.trans (freq_ge k)
  unfold majorant
  positivity

theorem majorant_estimate {f : Angle d → ℂ} {W : ℝ} (hC : 0 ≤ C) (hW : 0 < W)
    (hs : ContDiff ℝ ∞ (f ∘ project)) (hb : ∀ t, ‖f t‖ ≤ C*W)
    (hd : ∀ y, ‖iteratedFDeriv ℝ r (f ∘ project) y‖ ≤ C*W) (k : Label d) :
    ‖mFourierCoeff f k‖ ≤ majorant r C k * W := by
  have hc : Continuous f :=
    ((project_open d).isQuotientMap (project_continuous d) (project_surjective d)).continuous_iff.mpr
      hs.continuous
  obtain ⟨l,rfl⟩ := (Angular.frequencies d).surjective k
  have he := avg_decay hc hs (mul_nonneg hC hW.le) hd (fun y => hb (project y)) l
  change ‖avg f l‖ ≤ _
  rw [majorant,freq,Equiv.symm_apply_apply,mul_right_comm,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine he.trans_eq ?_
  rw [mul_right_comm C W,← max_mul_of_nonneg _ _ hW.le,mul_right_comm]

def UniformAt (p : Point d → ℝ) (r : ℕ) (C : ℝ) (f : Point d → Angle d → ℂ) :=
  ∀ ξ, ContDiff ℝ ∞ (f ξ ∘ project) ∧ (∀ t, ‖f ξ t‖ ≤ C*p ξ) ∧
    ∀ y, ‖iteratedFDeriv ℝ r (f ξ ∘ project) y‖ ≤ C*p ξ

namespace Classical
variable (A : Classical d)

abbrev AngularPair (d r : ℕ) := ℂ × (Point d [×(r)]→L[ℝ] ℂ)

def mixedAt (r : ℕ) (t : Angle d) (y ξ : Point d) : AngularPair d r :=
  (asAngular A.val ξ t,iteratedFDeriv ℝ r (asAngular A.val ξ ∘ project) y)

def MixedAt (r : ℕ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ t y, Differentiable ℝ (A.mixedAt r t y) ∧
    ∀ ξ, ‖fderiv ℝ (A.mixedAt r t y) ξ‖ ≤ D * level A.weight 1 ξ

end Classical
end BerryTabor.Toroidal.FourierLocal
