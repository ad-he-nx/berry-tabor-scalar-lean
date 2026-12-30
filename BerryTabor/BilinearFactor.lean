module

public import BerryTabor.BilinearSplit

@[expose] public section


/-! # Exact prefactor for the split form in Fourier normalization -/
noncomputable section
namespace BerryTabor.Bilinear
open Stationary MeasureTheory Filter Set Topology
open scoped ContDiff RealInnerProductSpace
variable {m : ℕ}


open Real Complex
open scoped ComplexConjugate

theorem signs_ne (i : Fin (m+m)) : signs m i ≠ 0 := by
  unfold signs
  cases (finSumFinEquiv.symm i : Fin m ⊕ Fin m) <;> simp

theorem root_pair {h : ℝ} (hh : 0 < h) :
    (I * h) ^ (1 / 2 : ℂ) * (-(I * h)) ^ (1 / 2 : ℂ) = h := by
  have he : conj (I * h) = -(I * h) := by simp
  have ha : (I * (h:ℂ)).arg ≠ π := by simp [arg_eq_pi_iff]
  rw [← he,conj_cpow _ _ ha]
  have hs : conj (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
  rw [hs,mul_conj,← Complex.sq_norm,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,
    norm_cpow_real,← Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _),norm_mul,norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]


theorem factor (m : ℕ) {h : ℝ} (hh : 0 < h) :
    prefactor (width (signs m) h) = (h:ℂ)^m := by
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have ha : (π:ℂ) / (-I * π * 1 / h) = I*h := by
    field_simp
    ring_nf
    simp
  have hb : (π:ℂ) / (-I * π * -1 / h) = -(I*h) := by
    field_simp
    ring_nf
    simp
  rw [prefactor,← (finSumFinEquiv (m := m) (n := m)).prod_comp,Fintype.prod_sum_type]
  simp only [width,signs,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,ofReal_neg,
    ofReal_one,ha,hb,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_pow,root_pair hh]

end BerryTabor.Bilinear

