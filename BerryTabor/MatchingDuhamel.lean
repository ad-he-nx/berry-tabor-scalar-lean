module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.NoncommRing

@[expose] public section


/-!
# Finite commutator expansion with an operator norm remainder

A single conjugation step after compact microlocal cutoffs takes place in
a Banach algebra of bounded operators. For a skew-adjoint generator the
norm of each derivative along the conjugation is constant. Thus a bound on
the first omitted iterated commutator controls the Taylor remainder without
a bound on the size of the generator itself. The estimate below uses the
Banach-valued Taylor bound with denominator n! at order n.
-/

noncomputable section

namespace BerryTabor.Matching

open NormedSpace Set

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The j-th iterated commutator with X. -/
def comm (X Y : A) : ℕ → A
  | 0 => Y
  | n + 1 => X * comm X Y n - comm X Y n * X

/-- Adjoint action along the real one-parameter group. -/
def conjugate (X Y : A) (t : ℝ) : A := exp (t • X) * Y * exp (t • (-X))

theorem hasDerivAt_conjugate (X Y : A) (t : ℝ) :
    HasDerivAt (conjugate X Y) (conjugate X (X * Y - Y * X) t) t := by
  have hd := ((hasDerivAt_exp_smul_const X t).mul_const Y).mul
    (hasDerivAt_exp_smul_const' (-X) t)
  convert hd using 1
  · rfl
  · unfold conjugate
    noncomm_ring

theorem iterated_conjugate (X Y : A) (n : ℕ) :
    iteratedDeriv n (conjugate X Y) = conjugate X (comm X Y n) := by
  induction n with
  | zero => simp [comm]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, comm]
    exact funext fun t => (hasDerivAt_conjugate X _ t).deriv

theorem conjugate_smooth (X Y : A) (n : ℕ) : ContDiff ℝ n (conjugate X Y) := by
  have h (m : ℕ) : Differentiable ℝ (iteratedDeriv m (conjugate X Y)) := by
    rw [iterated_conjugate]
    exact fun t => (hasDerivAt_conjugate _ _ t).differentiableAt
  exact contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun m _ => (h m).continuous, fun m _ => h m⟩

theorem iterated_conjugate_within (X Y : A) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (conjugate X Y) (Icc (0 : ℝ) 1) t =
      conjugate X (comm X Y n) t := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (conjugate_smooth X Y n).contDiffAt ht, iterated_conjugate]

theorem conjugate_taylor (X Y : A) (n : ℕ) :
    taylorWithinEval (conjugate X Y) n (Icc (0 : ℝ) 1) 0 1 =
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹) • comm X Y j := by
  induction n with
  | zero => simp [conjugate, comm]
  | succ n ih =>
    rw [taylorWithinEval_succ, Finset.sum_range_succ, ih, iterated_conjugate_within
      X Y (n + 1) (left_mem_Icc.mpr zero_le_one)]
    simp [conjugate, Nat.factorial_succ]

variable [StarRing A] [CStarRing A] [StarModule ℝ A]

theorem unitary_conjugation {X : A} (hX : X ∈ skewAdjoint A) (Y : A) (t : ℝ) :
    ‖conjugate X Y t‖ = ‖Y‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hskew : ∀ Z : A, Z ∈ skewAdjoint A → exp (t • Z) ∈ unitary A := by
    intro Z hZ
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp hZ, smul_neg]
  rw [conjugate, CStarRing.norm_mul_mem_unitary _ (hskew (-X) (neg_mem hX)),
    CStarRing.norm_mem_unitary_mul _ (hskew X hX)]

/-- Finite-order operator Duhamel expansion for a unitary conjugation. -/
theorem duhamel {X : A} (hX : X ∈ skewAdjoint A) (Y : A) (n : ℕ) :
    ‖exp X * Y * exp (-X) -
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹) • comm X Y j‖ ≤
      ‖comm X Y (n + 1)‖ / (n.factorial : ℝ) := by
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (n + 1) (conjugate X Y) (Icc (0 : ℝ) 1) t‖ ≤
        ‖comm X Y (n + 1)‖ := by
    rw [iterated_conjugate_within X Y _ ht, unitary_conjugation hX]
  have hs : ContDiffOn ℝ (n + 1) (conjugate X Y) (Icc (0 : ℝ) 1) := by
    simpa using (conjugate_smooth X Y (n + 1)).contDiffOn (s := Icc (0 : ℝ) 1)
  have he := taylor_mean_remainder_bound hs (right_mem_Icc.mpr zero_le_one) hb
  rw [conjugate_taylor] at he
  simpa [conjugate] using he

end BerryTabor.Matching
