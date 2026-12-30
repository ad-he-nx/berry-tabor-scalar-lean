module

public import BerryTabor.Filtered

@[expose] public section


/-! # Products of model unitaries and their exact intertwining identity -/
noncomputable section
namespace BerryTabor.Symbol
open NormedSpace

variable {A S : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [AddCommGroup S] [Module ℝ S] {K : ℕ}
    [StarRing A]

def twist (W P : Family A) : Family A := fun h => star (W h) * P h * W h

def append (W X : Family A) : Family A := fun h => W h * exp (-(X h))

/-- The order matters. X acts in the current action representation. -/
inductive Word (C : Calculus A S K) : Family A → Prop where
  | start : Word C 1
  | step {W X : Family A} : Word C W → X ∈ C.ops → (∀ h, X h ∈ skewAdjoint A) →
      Word C (append W X)

omit [NormedAlgebra ℝ A] in
lemma twist_one (P : Family A) : twist 1 P = P := by ext; simp [twist]

variable {C : Calculus A S K} {W X P : Family A}
    [CompleteSpace A] [CStarRing A]

theorem Word.unit (hw : Word C W) (h : ℝ) : W h ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  induction hw with
  | start => exact (unitary A).one_mem
  | step _ _ hsk ih =>
    exact (unitary A).mul_mem ih (exp_mem_unitary_of_mem_skewAdjoint (neg_mem (hsk h)))

theorem Word.intertwine (hw : Word C W) (P : Family A) (h : ℝ) :
    P h * W h = W h * twist W P h := by
  have he : W h * star (W h) = 1 := (hw.unit h).2
  rw [twist, ← mul_assoc, ← mul_assoc,he,one_mul]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [CStarRing A] in
lemma hermitian_twist (W : Family A) (hp : ∀ h, IsSelfAdjoint (P h)) (h : ℝ) :
    IsSelfAdjoint (twist W P h) := by
  rw [isSelfAdjoint_iff, twist, star_mul, star_mul, star_star, (hp h).star_eq,mul_assoc]

omit [CompleteSpace A] in
lemma twist_append (W P : Family A) (hs : ∀ h, X h ∈ skewAdjoint A) :
    twist (append W X) P = rotate X (twist W P) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  funext h
  simp only [twist, append, rotate, star_mul, star_exp, star_neg,
    skewAdjoint.mem_iff.mp (hs h), neg_neg, mul_assoc]

end BerryTabor.Symbol
