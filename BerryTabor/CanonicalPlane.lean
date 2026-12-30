module

public import BerryTabor.CanonicalMode
public import BerryTabor.BilinearPull

@[expose] public section


/-! # A uniform expansion for the action of the local kernel on a plane wave

At action J the variable v integrated below is the difference of the
auxiliary action and J. The dual variable is the lifted input angle.
The configuration coordinate x and the sheared position η are parameters.
-/
noncomputable section
namespace BerryTabor.Canonical
open Bilinear Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}

variable {S : E m × E m → ℝ} {t : ℝ} {q p : E m × E m → E m}
    {z : E m × E m → E m × E m} {y : E m × E m} {a : Point m × E m × E m → ℂ}

open Real Complex

def plane (S : E m × E m → ℝ) (t : ℝ) (a : Point m × E m × E m → ℂ)
    (u : Point m) (h : ℝ) :=
  (∫ r : E m × E m, a (u,r) *
    Bilinear.oscillation h (kernel S t ((u.1,r.2),u.2.1,u.2.2+r.1) + ⟪r.2,u.2.2⟫)) / (h:ℂ)^m

theorem plane_eq (S : E m × E m → ℝ) (t : ℝ)
    (a : Point m × E m × E m → ℂ) (u : Point m) (h : ℝ) :
    plane S t a u h =
      Bilinear.oscillation h (phase S t u) * Bilinear.integral (translated S) a u h := by
  rw [plane,Bilinear.integral,← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  rw [mode_identity]
  simp only [Bilinear.oscillation,Complex.ofReal_add,mul_add,add_div,Complex.exp_add]
  ring


theorem norm_osc (h s : ℝ) : ‖Bilinear.oscillation h s‖ = 1 := by
  simp [Bilinear.oscillation,Complex.norm_exp,Complex.div_re,mul_assoc]

theorem expansion (hs : ContDiff ℝ ∞ S) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (t : ℝ) :
    ∃ c : ℕ → Point m → ℂ, (∀ j, ContDiff ℝ ∞ (c j)) ∧
      (∀ y, GeneratedAt q p t z S y → ∀ x : E m, c 0 (x,y) = a ((x,y),0,(z y).1)) ∧
      ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Point m, ∀ h : ℝ, 0 < h →
        ‖plane S t a u h - Bilinear.oscillation h (phase S t u) *
          ∑ i ∈ Finset.range k, (h:ℂ)^i * c i u‖ ≤ B * h^k := by
  have hf := translated_smooth hs
  refine ⟨fun j u => jet (signs m) (amplitude hf hc ha u) j,
    Bilinear.coefficient hf hc ha,?_,?_⟩
  · intro y hy x
    exact (Bilinear.leading hf hc ha (x,y)).trans (by rw [incoming hy])
  · intro k
    obtain ⟨B,hB,hb⟩ := Bilinear.uniform hf hc ha k
    refine ⟨B,hB,fun u h hh => ?_⟩
    rw [plane_eq,← mul_sub,norm_mul,norm_osc,one_mul]
    exact hb u h hh

end BerryTabor.Canonical
