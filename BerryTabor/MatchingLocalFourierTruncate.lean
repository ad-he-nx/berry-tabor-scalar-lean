module

public import BerryTabor.MatchingLocalFourierPacket

@[expose] public section


/-!
# Removing the compact momentum restriction in a toroidal left symbol

A rapid exterior bound on the packet coefficients controls the error of
cutting any symbol of polynomial growth to a fixed momentum ball.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular Stationary
open Rare.Box (Point Label)
open scoped ContDiff RealInnerProductSpace FourierTransform

variable {d : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : E d × Z → ℝ} {a : Left.Params d Z → ℂ}

open IntegralActions (coord lattice)

theorem momentum_norm (k : Label d) {h : ℝ} (hh : 0 < h) :
    h * freq k = h + ‖momentum h k‖ := by
  let l := (Angular.frequencies d).symm k
  have he : momentum h k = h • (l : E d) := by
    apply (coord d).injective
    rw [map_smul]
    funext i
    have hu : label l = k := (Angular.frequencies d).apply_symm_apply k
    change momentum h k i = h * coord d l i
    rw [momentum_apply,label_coord,hu]
  rw [he,norm_smul,Real.norm_of_nonneg hh.le,freq,mul_add,mul_one]
  rfl

theorem reciprocal_summable :
    Summable fun k : Label d => (freq k ^ decayOrder d)⁻¹ := by
  apply (Angular.frequencies d).summable_iff.mp
  simp only [Function.comp_def,freq,Equiv.symm_apply_apply]
  exact RapidModes.summable_weight (lattice d) (Nat.lt_succ_self _)

theorem exterior_factor (k : Label d) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 1 ≤ ‖momentum h k‖) (m N : ℕ) :
    (h/‖momentum h k‖)^(N+(m+decayOrder d)) * freq k ^ m ≤
      (freq k ^ decayOrder d)⁻¹ * (2^(m+decayOrder d) * h^N) := by
  let t := h/‖momentum h k‖
  have ht : 0 ≤ t := by unfold t; positivity
  have hf := zero_lt_one.trans_le (freq_ge k)
  have he : t * freq k ≤ 2 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le hk),momentum_norm k hh]
    linarith
  have hd : t ≤ h := div_le_self hh.le hk
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ = (t * freq k)^(m+decayOrder d) * t^N := by
      change t ^ _ * _ * _ = _
      rw [mul_pow,pow_add t N,pow_add (freq k)]
      ring
    _ ≤ _ := by gcongr

def pointTerm (q : Point d → Angle d → ℂ) (v : C(Angle d,ℂ))
    (h : ℝ) (t : Angle d) (k : Label d) :=
  mFourierCoeff v k * (q (latticePoint h k) t * mFourier k t)

theorem truncate (N m : ℕ) {R B D : ℝ} (hr : 1 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ v : C(Angle d,ℂ),
      (∀ k, R ≤ ‖momentum h k‖ → ‖mFourierCoeff v k‖ ≤
        B * (h / ‖momentum h k‖)^(N+(m+decayOrder d))) →
      ∀ q b : Point d → Angle d → ℂ, ∀ t,
      (∀ k, ‖momentum h k‖ < R → q (latticePoint h k) t = b (latticePoint h k) t) →
      (∀ k, ‖q (latticePoint h k) t - b (latticePoint h k) t‖ ≤ D * freq k ^ m) →
      Summable (pointTerm b v h t) →
      ‖pointValue q v h t - pointValue b v h t‖ ≤ C*h^N := by
  let w (k : Label d) := (freq k ^ decayOrder d)⁻¹
  have hs : Summable w := reciprocal_summable
  have hw (k) : 0 ≤ w k := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (freq_ge _)) _)
  have hp : 0 ≤ ∑' k, w k := tsum_nonneg hw
  refine ⟨(∑' k, w k) * (B*D*2^(m+decayOrder d)),by positivity,?_⟩
  intro h hh hh' v hv q b t he hd hb
  let F (k) := pointTerm q v h t k - pointTerm b v h t k
  let L := B*D*2^(m+decayOrder d) * h^N
  have hL : 0 ≤ L := by unfold L; positivity
  have hf (k) : ‖F k‖ ≤ w k * L := by
    by_cases hk : ‖momentum h k‖ < R
    · simp only [F,pointTerm,he k hk,sub_self,norm_zero]
      exact mul_nonneg (hw _) hL
    have hu := le_of_not_gt hk
    unfold F pointTerm
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,unit_norm,mul_one]
    refine (mul_le_mul (hv k hu) (hd k) (norm_nonneg _)
      (by positivity)).trans ?_
    have ht := mul_le_mul_of_nonneg_left (exterior_factor k hh hh' (hr.trans hu) m N)
      (mul_nonneg hB hD)
    unfold w L
    linarith only [ht]
  have hz := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf (hs.mul_right _)
  have hu : Summable (pointTerm q v h t) := by
    simpa only [F,sub_add_cancel] using hz.of_norm.add hb
  change ‖∑' k, pointTerm q v h t k - ∑' k, pointTerm b v h t k‖ ≤ _
  rw [← hu.tsum_sub hb]
  exact (norm_tsum_le_tsum_norm hz).trans ((hz.tsum_le_tsum hf (hs.mul_right _)).trans_eq
    (by rw [tsum_mul_right]; unfold L; ring))

end BerryTabor.Toroidal.FourierLocal
