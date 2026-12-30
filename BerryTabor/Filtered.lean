module

public import BerryTabor.MatchingDuhamel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section


/-!
# Finite operator calculus, through order K−1

The symbol calculus enters as explicit hypotheses. Coefficients on the
subspace of classical families are linear. For bookkeeping we use linear
extensions to the whole space of families. No information is required of
these extensions outside the subspace.
-/
noncomputable section
namespace BerryTabor.Symbol
open Filter Topology NormedSpace

abbrev Family (A : Type*) := ℝ → A
def bracket {A : Type*} [Ring A] (X Y : Family A) : Family A :=
  fun h => X h * Y h - Y h * X h

def nest {A : Type*} [NormedRing A] (X Y : Family A) (j : ℕ) : Family A :=
  fun h => Matching.comm (X h) (Y h) j

def rotate {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (X Y : Family A) : Family A := fun h => exp (X h) * Y h * exp (-X h)

def Remainder {A : Type*} [NormedRing A] (K : ℕ) (Q : Family A) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖Q h‖ ≤ R * h^K

def Vanishes {A S : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [AddCommGroup S] [Module ℝ S] (c : ℕ → Family A →ₗ[ℝ] S) (K j : ℕ)
    (Q : Family A) : Prop := ∀ i, i < K → i < j → c i Q = 0

/-- Abstract inputs of the finite-order calculus. In particular closure
under taking exponentials or unitary conjugations is not assumed. -/
structure Calculus (A S : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [AddCommGroup S] [Module ℝ S] (K : ℕ) where
  ops : Submodule ℝ (Family A)
  c : ℕ → Family A →ₗ[ℝ] S
  comm : ∀ {X Y}, X ∈ ops → Y ∈ ops → bracket X Y ∈ ops
  gain : ∀ {X Y m n}, X ∈ ops → Y ∈ ops →
    Vanishes c K m X → Vanishes c K n Y → Vanishes c K (m+n+1) (bracket X Y)
  bound : ∀ {X}, X ∈ ops → Vanishes c K K X → Remainder K X
  negligible : ∀ {X}, Remainder K X → X ∈ ops ∧ Vanishes c K K X

variable {A S : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [AddCommGroup S] [Module ℝ S] {K : ℕ}
    (C : Calculus A S K) {X Y : Family A} {m : ℕ}
namespace Calculus

lemma nested (hx : X ∈ C.ops) (hy : Y ∈ C.ops)
    (hX : Vanishes C.c K m X) (j : ℕ) :
    nest X Y j ∈ C.ops ∧ Vanishes C.c K (j*(m+1)) (nest X Y j) := by
  induction j with
  | zero =>
    exact ⟨hy, fun i _ hi => by omega⟩
  | succ j ih =>
    rw [Nat.succ_mul, show j*(m+1)+(m+1) = m+j*(m+1)+1 by omega]
    exact ⟨C.comm hx ih.1,C.gain hx ih.1 hX ih.2⟩

def polynomial (X Y : Family A) (K : ℕ) : Family A :=
  ∑ j ∈ Finset.range (K+1), ((j.factorial : ℝ)⁻¹) • nest X Y j

lemma polynomial_mem (hx : X ∈ C.ops) (hy : Y ∈ C.ops) : polynomial X Y K ∈ C.ops :=
  Submodule.sum_mem _ (fun j _ => C.ops.smul_mem _
    (C.nested (m := 0) hx hy (fun i _ hi => by omega) j).1)


lemma polynomial_low (hx : X ∈ C.ops) (hy : Y ∈ C.ops)
    (hX : Vanishes C.c K m X) (hm : m+1 < K) {i : ℕ} (hi : i ≤ m+1) :
    C.c i (polynomial X Y K) = C.c i Y + C.c i (bracket X Y) := by
  let f := fun j => C.c i (((j.factorial : ℝ)⁻¹) • nest X Y j)
  have he : ∑ j ∈ ({0,1} : Finset ℕ), f j = ∑ j ∈ Finset.range (K+1), f j := by
    refine Finset.sum_subset (by intro j hj; simp at hj ⊢; omega) ?_
    intro j _ hj
    have hj2 : 2 ≤ j := by simp at hj; omega
    have hl := Nat.mul_le_mul_right (m+1) hj2
    have hh := (C.nested hx hy hX j).2 i (by omega) (by omega)
    simp [f,hh]
  rw [polynomial, map_sum, ← he]
  have h0 : nest X Y 0 = Y := rfl
  have h1 : nest X Y 1 = bracket X Y := rfl
  simp [f,h0,h1]

variable [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A]

lemma rotate_error (hx : X ∈ C.ops) (hy : Y ∈ C.ops)
    (hs : ∀ h, X h ∈ skewAdjoint A) :
    Remainder K (rotate X Y - polynomial X Y K) := by
  have hn := C.nested (m := 0) hx hy (fun i _ h => by omega) (K+1)
  obtain ⟨R,hR,hr⟩ := C.bound hn.1 (fun i hi _ => hn.2 i hi (by omega))
  refine ⟨R / K.factorial, by positivity, ?_⟩
  filter_upwards [hr] with h hh
  have he : polynomial X Y K h = ∑ j ∈ Finset.range (K+1),
      ((j.factorial : ℝ)⁻¹) • Matching.comm (X h) (Y h) j := by
    simp [polynomial,nest,Finset.sum_apply]
  rw [Pi.sub_apply, he, div_mul_eq_mul_div]
  exact (Matching.duhamel (hs h) (Y h) K).trans
    (div_le_div_of_nonneg_right hh (by positivity))

theorem rotate_low (hx : X ∈ C.ops) (hy : Y ∈ C.ops)
    (hX : Vanishes C.c K m X) (hm : m+1 < K) (hs : ∀ h, X h ∈ skewAdjoint A) :
    rotate X Y ∈ C.ops ∧ ∀ i ≤ m+1,
      C.c i (rotate X Y) = C.c i Y + C.c i (bracket X Y) := by
  obtain ⟨h0,h1⟩ := C.negligible (C.rotate_error hx hy hs)
  constructor
  · simpa only [sub_add_cancel] using C.ops.add_mem h0 (C.polynomial_mem hx hy)
  intro i hi
  have he := h1 i (by omega) (by omega)
  rw [map_sub,sub_eq_zero] at he
  exact he.trans (C.polynomial_low hx hy hX hm hi)

end Calculus
end BerryTabor.Symbol
