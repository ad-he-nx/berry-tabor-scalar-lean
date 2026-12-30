module

public import BerryTabor.RareRapidFilter

@[expose] public section


/-!
# Localization of a unitary word on a cutoff eigenspace

Let D be the diagonal action cutoff, equal to one on the retained
frequencies, and W a finite product of exponentials. The iterated
difference below proves
  ‖(1 − D)^K P W x‖ ≤ C h^K ‖x‖
whenever D x = x and P is any order-zero observable or the identity.
Only the multiplicative filtration and the gain under commutators enter.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Symbol

variable {A S : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [AddCommGroup S] [Module ℝ S] {K : ℕ}

section

variable [StarRing A]

def displacement (D W P : Family A) : ℕ → Family A
  | 0 => twist W P
  | n+1 => displacement D W P n * D - twist W D * displacement D W P n

variable [CompleteSpace A] [CStarRing A] [StarModule ℝ A]
    {C : Calculus A S K} {D W P Y : Family A}

theorem Word.increment (hw : Word C W) (hK : 1 < K) (hm : C.Multiplicative)
    (hd : D ∈ C.ops) (hy : Y ∈ C.ops) {n : ℕ} (hv : Vanishes C.c K n Y) :
    Y * D - twist W D * Y ∈ C.ops ∧
      Vanishes C.c K (n+1) (Y * D - twist W D * Y) := by
  obtain ⟨ht,ht'⟩ := hw.difference hK hd
  obtain ⟨hp,hp'⟩ := hm ht hy ht' hv
  have he : Y * D - twist W D * Y = (D - twist W D) * Y - bracket D Y := by
    change _ = _ - (D*Y - Y*D)
    rw [sub_mul]
    abel
  rw [he]
  refine ⟨C.ops.sub_mem hp (C.comm hd hy), fun i hi hi' => ?_⟩
  have hz : Vanishes C.c K 0 D := fun _ _ h => by omega
  rw [map_sub,hp' i hi (by omega),C.gain hd hy hz hv i hi (by omega),sub_self]

theorem Word.displacement_order (hw : Word C W) (hK : 1 < K) (hm : C.Multiplicative)
    (hd : D ∈ C.ops) (hp : P ∈ C.ops ∨ P = 1) (n : ℕ) :
    displacement D W P (n+1) ∈ C.ops ∧
      Vanishes C.c K (n+1) (displacement D W P (n+1)) := by
  induction n with
  | zero =>
    rw [displacement,displacement]
    rcases hp with hp|rfl
    · exact hw.increment hK hm hd (hw.twisted hK hp).1 (fun _ _ h => by omega)
    have ht : twist W 1 = 1 := by
      funext h
      rw [twist,Pi.one_apply,mul_one]
      exact (hw.unit h).1
    rw [ht,one_mul,mul_one]
    exact hw.difference hK hd
  | succ n ih =>
    rw [displacement]
    exact hw.increment hK hm hd ih.1 ih.2

theorem Word.displacement_error (hw : Word C W) (hK : 1 < K) (hm : C.Multiplicative)
    (hd : D ∈ C.ops) (hp : P ∈ C.ops ∨ P = 1) :
    Remainder K (displacement D W P K) := by
  have hh := hw.displacement_order hK hm hd hp (K-1)
  rw [Nat.sub_add_cancel hK.le] at hh
  exact C.bound hh.1 hh.2

end

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {C : Calculus (F →L[ℂ] F) S K} {D W P : Family (F →L[ℂ] F)}

theorem Word.displacement_apply (hw : Word C W) (h : ℝ) (P : Family (F →L[ℂ] F)) (n : ℕ)
    {x : F} (hx : D h x = x) :
    W h (displacement D W P n h x) = ((1 - D h)^n) (P h (W h x)) := by
  induction n with
  | zero =>
    rw [displacement,pow_zero]
    exact (DFunLike.congr_fun (hw.intertwine P h) x).symm
  | succ n ih =>
    have he (y : F) : W h (twist W D h y) = D h (W h y) :=
      (DFunLike.congr_fun (hw.intertwine D h) y).symm
    rw [displacement,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,
      sub_apply,mul_apply_eq_comp,
      mul_apply_eq_comp,hx,map_sub,he,ih,pow_succ',
      mul_apply_eq_comp,sub_apply,one_apply_eq_self]

theorem Word.localized (hw : Word C W) (hK : 1 < K) (hm : C.Multiplicative)
    (hd : D ∈ C.ops) (hp : P ∈ C.ops ∨ P = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : F, D h x = x →
      ‖((1 - D h)^K) (P h (W h x))‖ ≤ B * h^K * ‖x‖ := by
  obtain ⟨B,hB,hb⟩ := hw.displacement_error hK hm hd hp
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h hh
  intro x hx
  rw [← hw.displacement_apply h P K hx,
    ContinuousLinearMap.norm_map_of_mem_unitary (hw.unit h)]
  exact ((displacement D W P K h).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

end BerryTabor.Symbol
