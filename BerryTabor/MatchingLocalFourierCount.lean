module

public import BerryTabor.MatchingLocalFourier

@[expose] public section


/-!
# Weighted counting from localized frequency estimates

Estimated local Fourier residuals force most of the mass of any
bounded-energy eigenvector into the slightly enlarged frozen windows.
Bessel's inequality charges each Fourier mode only the local volume
of the squared partition function.
-/
noncomputable section
namespace BerryTabor.Toroidal.FourierFrame

open Matching Set Filter Topology
open scoped Classical

variable {J κ E Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype J] (F : FourierFrame J κ Y E)
    {P : Y →ₗ.[ℂ] Y} {q : J → κ → ℝ} {δ a c R r : ℝ} {s : J → Finset κ}

omit [CompleteSpace E] [Fintype J] in
theorem inside (b : HilbertBasis κ ℂ E) {u z : E} {t : Finset κ} {f : κ → ℝ}
    (hz : ∀ k, inner ℂ (b k) z = (f k : ℂ) * inner ℂ (b k) u)
    {e : ℝ} (hr : 0 < r) (ho : ∀ k ∉ t, r ≤ |f k - e|) :
    r^2 * ‖u‖^2 ≤ r^2 * ∑ k ∈ t, ‖inner ℂ (b k) u‖^2 + ‖z - (e:ℂ) • u‖^2 := by
  let g (k : κ) := if k ∈ t then ‖inner ℂ (b k) u‖^2 else 0
  have hg : HasSum g (∑ k ∈ t, ‖inner ℂ (b k) u‖^2) := by
    have hh := hasSum_sum_of_ne_finset_zero (f := g) (s := t) (fun k hk => ite_eq_right hk)
      (L := SummationFilter.unconditional κ)
    convert hh using 1
    exact Finset.sum_congr rfl fun k hk => (ite_eq_left hk).symm
  refine hasSum_le ?_ ((parseval b u).mul_left (r^2))
    ((hg.mul_left (r^2)).add (parseval b (z - (e:ℂ) • u)))
  intro k
  by_cases hk : k ∈ t
  · rw [show g k = _ from ite_eq_left hk]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [show g k = 0 from ite_eq_right hk,mul_zero,zero_add,inner_sub_right,hz,inner_smul_right,
    ← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (ho k hk) 2) (sq_nonneg _)

theorem eigen (he : F.Estimate P q δ) (hd : 0 ≤ δ)
    (v : P.domain) {e : ℝ} (hv : ‖(v:Y)‖ = 1) (hev : P v = (e:ℂ) • (v:Y))
    (hR : |e| ≤ R) (hr : 0 < r) (ho : ∀ j k, k ∉ s j → r ≤ |q j k - e|) :
    r^2 - δ*(1+R^2) ≤ r^2 * ∑ j, ∑ k ∈ s j,
      ‖inner ℂ (F.basis k) (F.channel j (v:Y))‖^2 := by
  obtain ⟨z,hz,herr⟩ := he v
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    inside F.basis (hz j) hr (ho j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,F.square,hv,one_pow,mul_one] at hs
  rw [hev,norm_smul,Complex.norm_real,Real.norm_eq_abs,hv,mul_one,one_pow] at herr
  simp only [map_smul] at herr
  have h := herr.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hR 2) 1) hd)
  linarith only [hs,h]

theorem count {ι : Type} [Fintype ι] (he : F.Estimate P q δ) (hd : 0 ≤ δ)
    (v : ι → P.domain) (e : ι → ℝ) (hv : Orthonormal ℂ (fun i => (v i : Y)))
    (hev : ∀ i, P (v i) = (e i:ℂ) • (v i:Y)) (hR : ∀ i, |e i| ≤ R)
    (hr : 0 < r) (ho : ∀ i j k, k ∉ s j → r ≤ |q j k - e i|) :
    (r^2 - δ*(1+R^2)) * (Fintype.card ι : ℝ) ≤
      r^2 * ∑ j, (s j).card * F.mass j := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    F.eigen he hd (v i) (hv.norm_eq_one i) (hev i) (hR i) hr (ho i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm,← Finset.mul_sum,
    Finset.sum_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _))
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := s j) fun k _ => F.bessel hv j k

end BerryTabor.Toroidal.FourierFrame
