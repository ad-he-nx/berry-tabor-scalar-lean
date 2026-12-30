module

public import BerryTabor.CanonicalDouble

@[expose] public section


/-! # The self-interaction kernel and its integrability -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

def joint (S : E m × E m → ℝ) (t : ℝ) (a c : Input m → ℂ)
    (h : ℝ) (I J x η v : E m) :=
  conj (Left.wave (phase S t) a h (η,I) x) *
    Left.wave (phase S t) c h (η-t • v,J) x

theorem conjugate (h s : ℝ) :
    conj (Bilinear.oscillation h s) = Bilinear.oscillation h (-s) := by
  simp only [Bilinear.oscillation,← Complex.exp_conj,map_mul,map_div₀,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_neg,map_ofNat]
  congr 1
  ring

theorem joint_eq (S : E m × E m → ℝ) (ht : t ≠ 0) (a c : Input m → ℂ)
    (h : ℝ) (I J x η v : E m) :
    let u : Input m := (h,η,I,J)
    joint S t a c h I J x η v =
      (weight a c t (u,v,x) * Bilinear.oscillation h
        (transverse S t (u,v) - transverse S t (u,0) - ⟪x,v⟫)) *
      Bilinear.oscillation h (S (η,J) - S (η,I)) := by
  dsimp only [joint,weight,Left.wave]
  rw [mul_assoc,← Left.character,← difference ht]
  simp only [map_mul,conjugate,sub_eq_add_neg,Left.character]
  ring


theorem joint_cont (hs : ContDiff ℝ ∞ S) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (t h : ℝ) (I J : E m) :
    Continuous (fun w : Point m => joint S t a c h I J w.1 w.2.1 w.2.2) := by
  have hp := (smooth_phase hs t).continuous
  have ha' := ha.continuous
  have hc' := hc.continuous
  unfold joint Left.wave Bilinear.oscillation
  fun_prop

theorem joint_compact (S : E m × E m → ℝ) (ht : t ≠ 0)
    (ha : HasCompactSupport a) (hc : HasCompactSupport c)
    (h : ℝ) (I J : E m) :
    HasCompactSupport (fun w : Point m => joint S t a c h I J w.1 w.2.1 w.2.2) := by
  let g (u : Input m × E m × E m) := (u.2.2,u.1.2.1,u.2.1)
  have hg : Continuous g := by unfold g; fun_prop
  refine HasCompactSupport.of_support_subset_isCompact ((weight_compact ha hc ht).image hg) ?_
  rintro ⟨x,η,v⟩ hw
  change joint S t a c h I J x η v ≠ 0 at hw
  rw [joint_eq S ht] at hw
  have he : weight a c t ((h,η,I,J),v,x) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  exact ⟨_,subset_closure he,rfl⟩

end BerryTabor.Canonical

