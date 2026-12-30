module

public import BerryTabor.RapidCalc

@[expose] public section


/-!
# Multiplicative orders and conjugation by a word

A product has order at least the sum of the orders. Commutators gain
one additional power. In particular any finite word built from bounded
skew generators preserves the principal coefficient of a conjugated
observable.
-/

open Filter Topology

noncomputable section

namespace BerryTabor.Symbol

variable {A S : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [AddCommGroup S] [Module ℝ S] {K : ℕ}

def Calculus.Multiplicative (C : Calculus A S K) : Prop :=
  ∀ {X Y : Family A} {m n : ℕ}, X ∈ C.ops → Y ∈ C.ops →
    Vanishes C.c K m X → Vanishes C.c K n Y →
    X*Y ∈ C.ops ∧ Vanishes C.c K (m+n) (X*Y)

variable [StarRing A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A]
    {C : Calculus A S K} {D W : Family A}

theorem Word.twisted (hw : Word C W) (hK : 1 < K) (hd : D ∈ C.ops) :
    twist W D ∈ C.ops ∧ C.c 0 (twist W D) = C.c 0 D := by
  induction hw with
  | start => rw [twist_one]; exact ⟨hd,rfl⟩
  | @step W X _ hx hs ih =>
    rw [twist_append _ _ hs]
    have hv (Z : Family A) : Vanishes C.c K 0 Z := fun _ _ h => by omega
    obtain ⟨hr,he⟩ := C.rotate_low hx ih.1 (hv _) hK hs
    exact ⟨hr,by rw [he 0 (by omega),C.gain hx ih.1 (hv _) (hv _) 0 (by omega)
      (by omega),add_zero,ih.2]⟩

theorem Word.difference (hw : Word C W) (hK : 1 < K) (hd : D ∈ C.ops) :
    D - twist W D ∈ C.ops ∧ Vanishes C.c K 1 (D - twist W D) := by
  obtain ⟨hm,he⟩ := hw.twisted hK hd
  refine ⟨C.ops.sub_mem hd hm,fun i _ hi => ?_⟩
  rw [show i = 0 by omega,map_sub,he,sub_self]

end BerryTabor.Symbol

namespace BerryTabor.Toroidal.RapidModes
open Symbol

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {K m n i : ℕ} {p r : ℕ → Modes J E L}

theorem product_zero
    (hp : ∀ i < K, i < m → p i = 0) (hr : ∀ i < K, i < n → r i = 0)
    (hi : i < K) (hj : i < m+n) : productSeq K p r i = 0 := by
  simp only [productSeq,Finset.sum_apply]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  rw [pair_low _ _ _ _ _ hi]
  split_ifs with h
  · by_cases hm : x < m
    · rw [hp x (Finset.mem_range.mp hx) hm,productTerm_zero_left]
    rw [hr y (Finset.mem_range.mp hy) (by omega),productTerm_zero_right]
  · rfl

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Submodule ℤ V} [DiscreteTopology M] [IsZLattice ℝ M]
    (θ : ℝ → J → V) (K : ℕ)

theorem multiplicative : (calculus (L := M) θ K).Multiplicative := by
  intro X Y m n hx hy hv hw
  have hp := (certificate hx).mul (certificate hy)
  refine ⟨⟨_,hp⟩,fun i hi hj => ?_⟩
  exact (congrFun hp.coeff_eq i).trans (product_zero hv hw hi hj)

end
end BerryTabor.Toroidal.RapidModes
