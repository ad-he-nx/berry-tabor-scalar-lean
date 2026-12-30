module

public import BerryTabor.RareHadamard
public import BerryTabor.RareNonstationaryGraph

@[expose] public section


/-!
# Resolving the amplitude along the critical set of a phase

The first coordinates are passive parameters (configuration and
angle). The last coordinates are integrated out. A regular phase
chart permits replacing the auxiliary phase derivatives by independent
coordinates. Its inverse, evaluated at zero, lands on the critical set.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BerryTabor.Critical

open Nonstationary (Variables)

abbrev Base (n m : ℕ) := Variables n × Variables m
abbrev Param (n m : ℕ) := ℝ × Base n m
abbrev Fiber (m : ℕ) := ℝ × (Fin m → ℝ)

variable {m n : ℕ}

def axis (i : Fin m) : Variables m := EuclideanSpace.basisFun (Fin m) ℝ i

def gradient (φ : Base n m → ℝ) (x : Base n m) : Fin m → ℝ :=
  fun i => fderiv ℝ φ x (0,axis i)

theorem gradient_smooth {φ : Base n m → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradient φ) :=
  contDiff_pi.mpr fun i => (hφ.fderiv_right (by simp)).clm_apply contDiff_const

structure Chart (n m : ℕ) where
  phase : Base n m → ℝ
  smooth : ContDiff ℝ ∞ phase
  K : Set (Base n m)
  compact : IsCompact K
  replace : Base n m × (Fin m → ℝ) → Base n m
  regular : ContDiff ℝ ∞ replace
  unchanged : ∀ x ∈ K, replace (x,gradient phase x) = x
  critical : ∀ x ∈ K, gradient phase (replace (x,0)) = 0

def consistent (C : Chart n m) (a : Param n m → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ p, p.2 ∉ C.K → a p = 0

structure Vanishing (C : Chart n m) where
  a : Param n m → ℂ
  smooth : ContDiff ℝ ∞ a
  zero : ∀ x, gradient C.phase x = 0 → a (0,x) = 0
  cut : Base n m → ℝ
  cutoff : ContDiff ℝ ∞ cut
  inside : tsupport cut ⊆ C.K
  supported : ∀ p, cut p.2 • a p = a p

def timeAxis (m : ℕ) : Fiber m := (1,0)

def gradAxis (i : Fin m) : Fiber m := (0,Pi.single i 1)

theorem decompose (p : Fiber m) :
    p = p.1 • timeAxis m + ∑ i, p.2 i • gradAxis i := by
  ext i
  · simp [timeAxis,gradAxis,Prod.fst_sum]
  · simp [timeAxis,gradAxis,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

namespace Vanishing

variable {C : Chart n m} (A : Vanishing C)

def lift (p : Base n m × Fiber m) : ℂ := A.a (p.2.1,C.replace (p.1,p.2.2))

theorem lift_smooth : ContDiff ℝ ∞ A.lift :=
  A.smooth.comp ((contDiff_fst.comp contDiff_snd).prodMk
    (C.regular.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

def linear (p : Param n m) : Fiber m →L[ℝ] ℂ :=
  A.cut p.2 • Hadamard.quotient A.lift (p.2,(p.1,gradient C.phase p.2))

theorem linear_smooth : ContDiff ℝ ∞ A.linear :=
  (A.cutoff.comp contDiff_snd).smul ((Hadamard.quotient_smooth A.lift_smooth).comp
    (contDiff_snd.prodMk (contDiff_fst.prodMk ((gradient_smooth C.smooth).comp contDiff_snd))))

def coefficient (v : Fiber m) (p : Param n m) := A.linear p v

theorem consistent_coefficient (v : Fiber m) : consistent C (A.coefficient v) := by
  refine ⟨A.linear_smooth.clm_apply contDiff_const,?_⟩
  intro p hp
  rw [coefficient,linear,image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport A.cut from fun hx => hp (A.inside hx)),zero_smul]
  rfl

theorem linear_value (p : Param n m) :
    A.linear p (p.1,gradient C.phase p.2) = A.a p := by
  rw [linear,smul_apply,Hadamard.quotient_eq A.lift_smooth]
  by_cases hp : p.2 ∈ C.K
  · change A.cut p.2 • (A.a (p.1,C.replace (p.2,gradient C.phase p.2)) -
      A.a (0,C.replace (p.2,0))) = _
    rw [C.unchanged p.2 hp,A.zero _ (C.critical p.2 hp),sub_zero,A.supported]
  · have hh := A.supported p
    rw [image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport A.cut from fun hx => hp (A.inside hx)),zero_smul] at hh ⊢
    exact hh

theorem resolution (p : Param n m) :
    A.a p = p.1 • A.coefficient (timeAxis m) p +
      ∑ i, gradient C.phase p.2 i • A.coefficient (gradAxis i) p := by
  rw [← A.linear_value p,decompose (m := m) (p.1,gradient C.phase p.2),map_add,map_smul,map_sum]
  simp only [map_smul,coefficient]

end Vanishing
end BerryTabor.Critical
