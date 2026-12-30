module

public import BerryTabor.MatchingLocalFourierScale
public import BerryTabor.MatchingLocalFourierTestMatrix

@[expose] public section


/-!
# One-order gain for weak Fourier equations

The principal mode differences and the discrepancy of the full symbol
each gain one order in momentum. The angular decay allows finitely many
extra moments for a fixed choice of elliptic growth exponent.
-/

noncomputable section
namespace BerryTabor.Toroidal.FourierLocal

open MeasureTheory Set Topology Filter UnitAddTorus Angular
open Rare.Box (Point Label)
open scoped ContDiff

variable {d : ℕ}

theorem switch_scalar {h t R T D F p : ℝ} {a b c : ℂ} {x y z : Point d}
    (j m : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hD : 0 ≤ D) (hF : 1 ≤ F) (hp : 0 ≤ p)
    (hy : ‖y-x‖ ≤ h*R) (hz : ‖z-y‖ ≤ h*T)
    (ha : ‖a‖ ≤ D*p)
    (hb : ‖b-a‖ ≤ h*D*F*(p*damp 1 x))
    (hc : ‖a-c‖ ≤ h*D*(p*damp 1 x)) :
    ‖b * (scale j m t y:ℂ) - (scale j m t z:ℂ) * c‖ ≤
      h*D*F*((1+R)^(j+1)*(1+T)^(j+1))*((j:ℝ)+m+2)*(p*decay (j+1) x) := by
  let L := (1+R)^(j+1)
  let K := (1+T)^(j+1)
  have hl : (1+R)^j ≤ L := pow_le_pow_right₀ (le_add_of_nonneg_right hR) (by omega)
  have hk : (1+T)^j ≤ K := pow_le_pow_right₀ (le_add_of_nonneg_right hT) (by omega)
  have hK : 1 ≤ K := one_le_pow₀ (le_add_of_nonneg_right hT)
  have hL : 0 ≤ L := by unfold L; positivity
  have hd := (decay_pos j x).le
  have hd' := (damp_pos zero_le_one x).le
  have hF' := zero_le_one.trans hF
  have hy' := (decay_shift j hh hh' hR hy).trans (mul_le_mul_of_nonneg_right hl hd)
  have h₁ : scale j m t y ≤ K * (L * decay j x) :=
    ((scale_le j m ht y).trans hy').trans (le_mul_of_one_le_left (by positivity) hK)
  have h₂ : scale j m t z ≤ K * (L * decay j x) :=
    ((scale_le j m ht z).trans (decay_shift j hh hh' hT hz)).trans
      (mul_le_mul hk hy' (decay_pos _ _).le (zero_le_one.trans hK))
  have h₃ : |scale j m t z - scale j m t y| ≤
      h * ((j:ℝ)+m) * K * (L * decay (j+1) x) :=
    (scale_diff j m ht ht' hh hh' hT hz).trans (mul_le_mul_of_nonneg_left
      (decay_shift (j+1) hh hh' hR hy) (by have := zero_le_one.trans hK; positivity))
  have h₄ : ‖a-c‖ ≤ h*D*F*(p*damp 1 x) := hc.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hF) (by positivity))
  have h₅ := ha.trans (show D*p ≤ D*F*p from
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD hF) hp)
  have he : b * (scale j m t y:ℂ) - (scale j m t z:ℂ) * c =
      (b-a) * (scale j m t y:ℂ) + (a-c) * (scale j m t z:ℂ) -
        a * ((scale j m t z:ℂ) - (scale j m t y:ℂ)) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg (scale_pos j m ht y).le,
    Complex.norm_of_nonneg (scale_pos j m ht z).le,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (add_le_add (mul_le_mul hb h₁ (scale_pos j m ht y).le (by positivity))
    (mul_le_mul h₄ h₂ (scale_pos j m ht z).le (by positivity)))
    (mul_le_mul h₅ h₃ (abs_nonneg _) (by positivity))).trans_eq
      (by unfold K L decay; ring)

/-- Frequency-space symbol estimates. The degree bounding the growth of
the order function may be much larger than its true order. -/
structure Order (A : Principal d) (a : ℝ → Label d → Point d → ℂ) (m : ℕ) : Prop where
  growth : ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, level A.weight m ξ ≤ M
  bounds : ∀ r : ℕ, ∃ (N : ℕ) (D : Label d → ℝ), (∀ k, 0 ≤ D k) ∧
    Summable (fun k => D k * freq k ^ r) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ k l n,
      let ξ := latticePoint h n
      ‖A.mode k ξ‖ ≤ D k * A.weight ξ ∧
      ‖A.mode k (latticePoint h (n+l)) - A.mode k ξ‖ ≤
        h * D k * freq l ^ N * level A.weight 1 ξ ∧
      ‖A.mode k ξ - a h k ξ‖ ≤ h * D k * level A.weight 1 ξ

namespace Order

variable {A : Principal d} {a : ℝ → Label d → Point d → ℂ} {m : ℕ}

theorem scale_error (ho : Order A a m) (j : ℕ) :
    ∃ (N : ℕ) (B : Label d → ℝ), Summable B ∧ (∀ k, 0 ≤ B k) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ScaleError A (a h) (level A.weight (j+1)) (scale j m t) N B h := by
  obtain ⟨N,D,hD,hs,hb⟩ := ho.bounds (j+1)
  let L := coordBound d
  let C := (1+L)^(j+1) * (1+L)^(j+1) * ((j:ℝ)+m+2)
  have hl : 0 ≤ L := norm_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨N+(j+1),fun k => D k * freq k ^ (j+1) * C,hs.mul_right _,
    fun k => mul_nonneg (mul_nonneg (hD k) (pow_nonneg (zero_le_one.trans (freq_ge k)) _)) hC,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with h he (hh : 0 < h) (hh' : h < 1)
  intro t ht ht' k l n
  have hk := zero_le_one.trans (freq_ge k)
  have hu := zero_le_one.trans (freq_ge l)
  have hm (r s : Label d) : ‖latticePoint h (s+r) - latticePoint h s‖ ≤ h*(L*freq r) :=
    (latticeStep h hh r s).trans_eq (mul_assoc _ _ _)
  obtain ⟨h₁,h₂,h₃⟩ := he k l n
  simp only [level,decay,pow_one] at h₂ h₃
  have hr (k : Label d) : 1+L*freq k ≤ (1+L)*freq k := by linarith [freq_ge k]
  have hw := (A.pos (latticePoint h n)).le
  refine (switch_scalar j m ht ht' hh hh'.le (mul_nonneg hl hu) (mul_nonneg hl hk)
    (hD k) (one_le_pow₀ (freq_ge l)) hw (hm _ _) (hm _ _) h₁ h₂ h₃).trans ?_
  have hd := (decay_pos (j+1) (latticePoint h n)).le
  have hp := hD k
  calc
    _ ≤ h * D k * freq l ^ N *
        (((1+L)*freq l)^(j+1) * ((1+L)*freq k)^(j+1)) *
        ((j:ℝ)+m+2)*(A.weight (latticePoint h n)*decay (j+1) (latticePoint h n)) := by
      gcongr <;> apply hr
    _ = _ := by unfold C level; rw [mul_pow,mul_pow,pow_add (freq l)]; ring

end Order
end BerryTabor.Toroidal.FourierLocal
