module

public import BerryTabor.CanonicalDoubleFubini
public import BerryTabor.CanonicalDoubleMark

@[expose] public section


/-! # Exact two-mode pairing as an integral with a smooth compact amplitude -/
noncomputable section
namespace BerryTabor.Canonical
open scoped ComplexConjugate
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ} {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m}

variable {a c : Input m → ℂ}

def pairedIntegral (S : E m × E m → ℝ) (a : Input m → ℂ) (h : ℝ) (I J : E m) :=
  ∫ η, a (h,η,I,J) * Bilinear.oscillation h (S (η,J)-S (η,I))

theorem pair_supported (hs : ContDiff ℝ ∞ S) (ht : 0 < t)
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hca : HasCompactSupport a) (hcc : HasCompactSupport c) :
    ∃ b : Input m → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ u, (∀ v, weight a c t (u,v) = 0) → b u = 0) ∧
      (∀ h : ℝ, 0 < h → ∀ I J, pairing S t a c h I J =
        ((t:ℂ)*h)^m * pairedIntegral S b h I J) ∧
      (∀ y, GeneratedAt q p t z S y → ∀ I, b (0,y.1,I,y.2) =
        conj (a (0,q (z y),y.1,I)) * c (0,q (z y),y)) := by
  let τ := ContinuousLinearMap.fst ℝ ℝ (Point m)
  have hf := transverse_smooth hs t
  have hw := weight_smooth ha hc t
  have hk := weight_compact hca hcc ht.ne'
  let b := Bilinear.symbol hf hk hw τ

  refine ⟨b,Bilinear.smooth_symbol hf hk hw τ,Bilinear.compact_symbol hf hk hw τ,
    Bilinear.supported hf hk hw τ,?_,?_⟩
  · intro h hh I J
    have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have he (η : E m) : (∫ r : E m × E m, joint S t a c h I J r.2 η r.1) =
        (h:ℂ)^m * (b (h,η,I,J) * Bilinear.oscillation h (S (η,J)-S (η,I))) := by
      have hb : b (h,η,I,J) = Bilinear.integral (transverse S t) (weight a c t) (h,η,I,J) h :=
        Bilinear.exact_symbol hf hk hw τ _ hh
      simp only [joint_eq S ht.ne',integral_mul_const,hb,Bilinear.integral,← mul_assoc,
        mul_div_cancel₀ _ (pow_ne_zero _ hh')]
    have hx := pair_swap hs ht ha hc hca hcc h I J
    simp only [he,integral_const_mul] at hx
    rw [pairedIntegral,mul_pow,mul_assoc,hx,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht'),one_mul]
  · intro y hy I
    rw [show b (0,y.1,I,y.2) = _ from Bilinear.zero_symbol hf hk hw τ (0,y.1,I,y.2) rfl,
      transverse_value hy]
    simp [weight]

theorem pair_formula (hs : ContDiff ℝ ∞ S) (ht : 0 < t)
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hca : HasCompactSupport a) (hcc : HasCompactSupport c) :
    ∃ b : Input m → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ h : ℝ, 0 < h → ∀ I J, pairing S t a c h I J =
        ((t:ℂ)*h)^m * pairedIntegral S b h I J) ∧
      (∀ y, GeneratedAt q p t z S y → ∀ I, b (0,y.1,I,y.2) =
        conj (a (0,q (z y),y.1,I)) * c (0,q (z y),y)) := by
  obtain ⟨b,hb,hk,_,he,hv⟩ := pair_supported (q := q) (p := p) (z := z) hs ht ha hc hca hcc
  exact ⟨b,hb,hk,he,hv⟩

end BerryTabor.Canonical
