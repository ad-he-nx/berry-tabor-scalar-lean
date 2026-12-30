module

public import BerryTabor.Remainder

@[expose] public section


/-!
# Polynomial polar correction

The polynomial starts with X, so its evaluation on a compactly
supported Gram family is in the nonunital Weyl calculus. Newton's
iteration squares the defect at each step. Only a fixed power of
the original defect is needed in the subsequent local estimates.
-/

open Filter Topology Polynomial

noncomputable section

namespace BerryTabor.Polar
open Symbol

def poly : ℕ → ℝ[X]
  | 0 => X
  | i+1 => C (3/2) * poly i + C (-(1/2)) * (X * poly i * poly i * poly i)

def error (i : ℕ) := 1 - X * poly i * poly i

theorem error_step (i : ℕ) :
    error (i+1) = C (1/4) * ((3 + error i) * error i ^ 2) := by
  have he : 2 * poly (i+1) = 3 * poly i - X * poly i * poly i * poly i := by
    have hc : (2 : ℝ[X]) = C 2 := (map_ofNat C 2).symm
    rw [poly,mul_add,hc,← mul_assoc,← map_mul,← mul_assoc (C 2),← map_mul]
    norm_num
    rw [map_ofNat]
    ring
  have hh : 4 * error (i+1) = (3 + error i) * error i ^ 2 := by
    calc
      _ = 4 - X * (2 * poly (i+1)) ^ 2 := by rw [error]; ring
      _ = _ := by rw [he,error]; ring
  rw [← hh,← mul_assoc]
  have hc : C (1/4 : ℝ) * 4 = 1 := by
    rw [show (4 : ℝ[X]) = C 4 from (map_ofNat C 4).symm,← map_mul]; norm_num
  rw [hc,one_mul]

theorem divides (i : ℕ) : (1-X)^(i+1) ∣ error i := by
  induction i with
  | zero =>
    exact ⟨1 + X + X^2,by simp only [error,poly]; ring⟩
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih
    rw [error_step,hr]
    refine ⟨C (1/4) * (3 + (1-X)^(i+1)*r) * (1-X)^i * r^2,?_⟩
    rw [pow_succ (1-X) (i+1),pow_succ (1-X) i]
    ring

variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] {G T : Family B} {K : ℕ}

def correction (K : ℕ) (G : Family B) : Family B := aeval G (poly K)

theorem correction_zero (G : Family B) : correction 0 G = G := by
  rw [correction,poly,aeval_X]

theorem correction_step (m : ℕ) (G : Family B) :
    correction (m+1) G = (3/2 : ℝ) • correction m G +
      (-(1/2) : ℝ) • (G * correction m G * correction m G * correction m G) := by
  simp only [correction,poly,map_add,map_mul,aeval_X,aeval_C,Algebra.smul_def]

theorem commute (G : Family B) (m : ℕ) :
    correction m G * G = G * correction m G := by
  have he := congrArg (aeval G) (mul_comm (poly m) X)
  simpa only [correction,map_mul,aeval_X] using he

omit [NormedAlgebra ℝ B] in
theorem bounded_power (h : Remainder 0 G) (n : ℕ) : Remainder 0 (G^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨‖(1:B)‖,norm_nonneg _,Eventually.of_forall fun x => by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h

theorem bounded_eval (h : Remainder 0 G) (p : ℝ[X]) : Remainder 0 (aeval G p) := by
  rw [aeval_eq_sum_range]
  exact Remainder.sum _ fun n _ => (bounded_power h n).smul _

theorem residual (h : Remainder 0 G) (hT : Remainder K ((1-G)^K * T)) :
    let N := correction K G
    Remainder K ((1-G*N*N)*T) := by
  obtain ⟨p,hp⟩ := dvd_trans (pow_dvd_pow (1-X) (Nat.le_succ K)) (divides K)
  rw [mul_comm] at hp
  have he := congrArg (aeval G) hp
  simp only [error,map_mul,map_sub,map_one,map_pow,aeval_X] at he
  unfold correction
  dsimp only
  rw [he,mul_assoc]
  simpa only [Nat.zero_add] using (bounded_eval h p).mul hT

theorem selfAdjoint [StarRing B] [StarModule ℝ B] (h : IsSelfAdjoint G) (K : ℕ) :
    IsSelfAdjoint (correction K G) := by
  rw [correction,aeval_eq_sum_range]
  simp only [IsSelfAdjoint,star_sum,star_smul,star_pow,star_trivial,show star G = G from h]

end BerryTabor.Polar
