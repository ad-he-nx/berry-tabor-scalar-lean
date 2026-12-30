module

public import BerryTabor.MatchingWaveModel

@[expose] public section


/-!
# One toroidal normal form on several disjoint cells

The Hilbert space, operators and transformations remain those of the
original torus. Only the coefficient functions are repeated. Every
step of the normalization therefore uses the same generator as the
single global chart.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Symbol

variable {E J A Λ : Type} [NormedRing A] [NormedAlgebra ℝ A] {K : ℕ}

def repeatCoeff (J : Type) (C : Calculus A (Modes Unit E Λ) K)
    (i : ℕ) : Family A →ₗ[ℝ] Modes J E Λ where
  toFun Q _ := C.c i Q ()
  map_add' X Y := by funext j; simp [map_add]
  map_smul' t X := by funext j; simp [map_smul]

variable (J : Type) [Nonempty J] (C : Calculus A (Modes Unit E Λ) K)

theorem repeat_vanishes {m : ℕ} {Q : Family A} :
    Vanishes (repeatCoeff J C) K m Q ↔ Vanishes C.c K m Q := by
  constructor
  · intro h i hi hm
    funext j
    exact congrFun (h i hi hm) (Classical.arbitrary J)
  · intro h i hi hm
    funext j
    exact congrFun (h i hi hm) ()

def repeated : Calculus A (Modes J E Λ) K where
  ops := C.ops
  c := repeatCoeff J C
  comm := C.comm
  gain hx hy hX hY := (repeat_vanishes J C).mpr
    (C.gain hx hy ((repeat_vanishes J C).mp hX) ((repeat_vanishes J C).mp hY))
  bound hx hv := C.bound hx ((repeat_vanishes J C).mp hv)
  negligible hr := ⟨(C.negligible hr).1,(repeat_vanishes J C).mpr (C.negligible hr).2⟩

@[simp] theorem repeated_apply (i : ℕ) (Q : Family A) (j : J) :
    (repeated J C).c i Q j = C.c i Q () := rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E}
    [StarRing A] {C : Calculus A (Modes Unit E L) K} {H : Unit → E → ℝ}
    {freq : Unit → E → E} (R : WeylRules C H freq)

omit [InnerProductSpace ℝ E] [StarRing A] in
theorem repeated_principal {P : Family A} (hp : C.c 0 P = principal H L) :
    (repeated J C).c 0 P = principal (fun _ => H ()) L := by
  funext j
  exact congrFun hp ()

def repeatedRules : WeylRules (repeated J C) (fun _ => H ()) (fun _ => freq ()) where
  quantize m a := R.quantize m (fun _ => a (Classical.arbitrary J))
  skew hq hs m hm δ hδ τ hτ := by
    obtain ⟨hx,hsk,hv,he⟩ := R.skew hq hs m hm δ hδ τ hτ
    exact ⟨hx,hsk,(repeat_vanishes J C).mpr hv,funext fun _ => congrFun he ()⟩
  leading hx hy hm hv he j x k := by
    have hu : C.c 0 _ = principal H L := funext fun _ => congrFun he (Classical.arbitrary J)
    exact R.leading hx hy hm ((repeat_vanishes J C).mp hv) hu () x k

theorem repeated_steps (P : Family A) (δ : ℝ) (τ m : ℕ) :
    (repeatedRules J R).steps P δ τ m = R.steps P δ τ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [WeylRules.steps,WeylRules.steps,ih]
    rfl

variable {J} {H' : J → E → ℝ} {freq' : J → E → E}

def repeatedRulesFor (hh : H' = fun _ => H ()) (hf : freq' = fun _ => freq ()) :
    WeylRules (repeated J C) H' freq' := by
  subst H' freq'
  exact repeatedRules J R

theorem repeated_steps_for (hh : H' = fun _ => H ()) (hf : freq' = fun _ => freq ())
    (P : Family A) (δ : ℝ) (τ m : ℕ) :
    (repeatedRulesFor R hh hf).steps P δ τ m = R.steps P δ τ m := by
  subst H' freq'
  exact repeated_steps J R P δ τ m

end BerryTabor.Toroidal
