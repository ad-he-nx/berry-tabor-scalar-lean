module

public import BerryTabor.RareJacobian

@[expose] public section


/-!
# Quantitative bounds for inverse-branch densities

For the coefficient branch, the derivative J has Lipschitz constant of order
h and J ≥ m = A/2. Bounding that Lipschitz constant by a multiple of m is
enough to get the required density variation of order 1/A².
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BerryTabor.Rare

lemma abs_ratio_diff {x y u v m W C D : ℝ} (hm : 0 < m)
    (hu : m ≤ u) (hv : m ≤ v) (hw : |x-y| ≤ W)
    (hc : |y| ≤ C) (hd : |u-v| ≤ D) :
    |x/u - y/v| ≤ W/m + C*D/m^2 := by
  have hu' := hm.trans_le hu
  have hv' := hm.trans_le hv
  refine (abs_sub_le _ (y/u) _).trans (add_le_add ?_ ?_)
  · rw [← sub_div,abs_div,abs_of_pos hu']
    exact (div_le_div_of_nonneg_right hw hu'.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hw) hm hu)
  · rw [show y/u - y/v = y*(v-u)/(u*v) by field_simp,
      abs_div, abs_mul, abs_sub_comm v u, abs_of_pos (mul_pos hu' hv')]
    have he := mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)
    exact (div_le_div_of_nonneg_right he (mul_pos hu' hv').le).trans
      (div_le_div_of_nonneg_left ((by positivity : 0 ≤ |y| * |u-v|).trans he)
        (sq_pos_of_pos hm) (by rw [sq]; exact mul_le_mul hu hv hm.le hu'.le))

/-- The density of the constant coefficient. Bounds only on the closed
coefficient interval are used in the proof. -/
structure Weight (a b C W : ℝ) where
  w : ℝ → ℝ
  ends : w a = 0 ∧ w b = 0
  nonneg : ∀ x ∈ Icc a b, 0 ≤ w x
  bounded : ∀ x ∈ Icc a b, w x ≤ C
  lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |w x - w y| ≤ W * |x-y|
  C_nonneg : 0 ≤ C
  W_nonneg : 0 ≤ W

def Weight.law {a b C W : ℝ} (P : Weight a b C W) : Measure ℝ :=
  (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (P.w x))

namespace Branch

variable {a b m C W D : ℝ} (B : Branch a b m)

/-- A bound for the Jacobian along a single interval. -/
def Regular (D : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |B.J x - B.J y| ≤ D * m * |x - y|

theorem jacobian_diff (F : Branch a b m) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hf : ∀ x ∈ Icc a b, |B.f x - F.f x| ≤ δ)
    (hj : ∀ x ∈ Icc a b, |B.J x - F.J x| ≤ η)
    (hr : B.Regular D) (e t : ℝ) :
    |B.J (B.inv e) - F.J (F.inv t)| ≤ D * (|e-t| + δ) + η := by
  refine (abs_sub_le _ (B.J (F.inv t)) _).trans (add_le_add ?_ (hj _ (F.mem t)))
  refine (hr _ (B.mem e) _ (F.mem t)).trans ?_
  rw [mul_assoc, mul_comm m]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ B.pos).mp (B.inv_dist F hδ hf e t)) hD

/-- Stability in both the branch and the target energy. -/
theorem density_diff (F : Branch a b m) (P : Weight a b C W) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hf : ∀ x ∈ Icc a b, |B.f x - F.f x| ≤ δ)
    (hj : ∀ x ∈ Icc a b, |B.J x - F.J x| ≤ η)
    (hr : B.Regular D) (e t : ℝ) :
    |B.density P.w e - F.density P.w t| ≤
      ((W + C * D) * (|e-t| + δ) + C * η) / m^2 := by
  rw [B.density_clamped P.ends.1 P.ends.2, F.density_clamped P.ends.1 P.ends.2]
  have hw := (P.lip _ (B.mem e) _ (F.mem t)).trans (mul_le_mul_of_nonneg_left
    (B.inv_dist F hδ hf e t) P.W_nonneg)
  have hc : |P.w (F.inv t)| ≤ C := by
    rw [abs_of_nonneg (P.nonneg _ (F.mem t))]
    exact P.bounded _ (F.mem t)
  refine (abs_ratio_diff B.pos (B.lower _ (B.mem e)) (F.lower _ (F.mem t)) hw hc
    (B.jacobian_diff F hδ hD hf hj hr e t)).trans_eq ?_
  ring

theorem density_space (F : Branch a b m) (P : Weight a b C W)
    {R h : ℝ} (hRh : 0 ≤ R*h) (hD : 0 ≤ D)
    (hf : ∀ x ∈ Icc a b, |B.f x - F.f x| ≤ R*h)
    (hj : ∀ x ∈ Icc a b, |B.J x - F.J x| ≤ R*h)
    (hr : B.Regular D) (e : ℝ) :
    |B.density P.w e - F.density P.w e| ≤ (W + C * D + C) * R * h / m^2 := by
  refine (B.density_diff F P hRh hD hf hj hr e e).trans_eq ?_
  rw [sub_self, abs_zero]
  ring

theorem density_lip (P : Weight a b C W) (hD : 0 ≤ D) (hr : B.Regular D) (e t : ℝ) :
    |B.density P.w e - B.density P.w t| ≤ (W + C * D) / m^2 * |e - t| := by
  refine (B.density_diff B P (η := 0) (δ := 0) le_rfl hD (by simp) (by simp) hr e t).trans_eq ?_
  ring

theorem marginal (P : Weight a b C W) (hD : 0 ≤ D) (hr : B.Regular D) (hf : Measurable B.f) :
    Marginal P.law B.f (B.density P.w) ((W + C * D) / m^2) := by
  refine ⟨?_, B.density_nonneg P.nonneg, B.pushforward P.w hf, B.density_lip P hD hr⟩
  have hp := P.C_nonneg
  have hq := P.W_nonneg
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(W + C * D) / m^2, by positivity⟩) ?_).continuous
  intro e t
  rw [Real.dist_eq, Real.dist_eq]
  exact B.density_lip P hD hr e t

end Branch
end BerryTabor.Rare
