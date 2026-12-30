module

public import BerryTabor.BilinearFactor

@[expose] public section


/-! # Counting the two signs via semidefinite planes and pairing Fresnel roots -/
noncomputable section
namespace BerryTabor.Canonical.PhaseBridge
open Set Filter Topology Stationary

variable {m d : ℕ}

theorem enough (σ : Fin m → ℝ) (r : ℝ) (hr : r^2 = 1)
    (hs : ∀ i, σ i = r ∨ σ i = -r)
    (L : E d →ₗ[ℝ] E m) (hi : Function.Injective L)
    (hp : ∀ v, 0 ≤ r * Stationary.form σ (L v)) :
    d ≤ (Finset.univ.filter fun i => σ i = r).card := by
  let S := Finset.univ.filter fun i => σ i = r
  let J : E d →ₗ[ℝ] (S → ℝ) := {
    toFun := fun x i => L x i.val
    map_add' := by intro x y; ext i; simp
    map_smul' := by intro c x; ext i; simp }
  have hj : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : r * Stationary.form σ (L x) = -‖L x‖ ^ 2 := by
      rw [Stationary.form,EuclideanSpace.norm_sq_eq,Finset.mul_sum,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs,sq_abs]
      rcases hs i with h|h
      · have hz : L x i = 0 := congrFun hx ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
        rw [hz]; ring
      rw [h,← mul_assoc,mul_neg,← sq,hr]
      ring
    have h := hp x
    rw [he] at h
    apply hi
    rw [map_zero,← norm_eq_zero]
    nlinarith
  have hd := LinearMap.finrank_le_finrank_of_injective hj
  rw [Module.finrank_pi,Fintype.card_coe] at hd
  simpa only [E, finrank_euclideanSpace_fin] using hd

theorem balanced {σ : Fin (d+d) → ℝ} (hs : ∀ i, σ i = -1 ∨ σ i = 1)
    (B C : E d →ₗ[ℝ] E (d+d)) (hb : Function.Injective B) (hc : Function.Injective C)
    (hp : ∀ x, 0 ≤ Stationary.form σ (B x)) (hn : ∀ x, Stationary.form σ (C x) ≤ 0) :
    (Finset.univ.filter fun i => σ i = 1).card = d ∧
    (Finset.univ.filter fun i => σ i ≠ 1).card = d := by
  have h₁ := enough σ 1 (by norm_num) (fun i => (hs i).symm) B hb
    (fun x => by simpa using hp x)
  have h₂ := enough σ (-1) (by norm_num) (fun i => by simpa using hs i) C hc
    (fun x => by simpa using hn x)
  have he : (Finset.univ.filter fun i => σ i = -1) =
      (Finset.univ.filter fun i => σ i ≠ 1) := by
    ext i
    rcases hs i with h|h <;> norm_num [h]
  rw [he] at h₂
  have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => σ i = 1)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  change (Finset.univ.filter fun i => σ i = 1).card +
    (Finset.univ.filter fun i => σ i ≠ 1).card = d+d at hh
  omega

theorem paired_roots {σ : Fin (d+d) → ℝ} (hs : ∀ i, σ i = -1 ∨ σ i = 1)
    (hp : (Finset.univ.filter fun i => σ i = 1).card = d)
    (hn : (Finset.univ.filter fun i => σ i ≠ 1).card = d)
    {h : ℝ} (hh : 0 < h) : prefactor (width σ h) = (h:ℂ)^d := by
  let F (x : ℝ) := ((Real.pi:ℂ) / (-Complex.I * Real.pi * x / h)) ^ (1 / 2 : ℂ)
  have hprod : ∏ i, F (σ i) = (F 1)^d * (F (-1))^d := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i = 1)]
    congr 1
    · rw [← congrArg (fun n : ℕ => F 1 ^ n) hp]
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => congrArg F (Finset.mem_filter.mp hi).2
    · rw [← congrArg (fun n : ℕ => F (-1) ^ n) hn]
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => congrArg F
        ((hs i).resolve_right (Finset.mem_filter.mp hi).2)
  change ∏ i, F (σ i) = _
  rw [hprod,← mul_pow]
  have hf : F 1 * F (-1) = h := by
    have ha := Bilinear.factor 1 hh
    change ∏ i, F (Bilinear.signs 1 i) = (h:ℂ)^1 at ha
    rw [← (finSumFinEquiv (m := 1) (n := 1)).prod_comp,Fintype.prod_sum_type] at ha
    simpa [Bilinear.signs] using ha
  rw [hf]

end BerryTabor.Canonical.PhaseBridge
