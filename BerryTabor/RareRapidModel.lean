module

public import BerryTabor.RareRapidColumn

@[expose] public section


/-! # The rapid toroidal model on finitely many action charts -/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol Filter Topology
open scoped ContDiff

theorem raw_bound {E J Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Λ] {a : Modes J E Λ} (ha : RapidModes a) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x (k : Λ), ‖a j x k‖ * ‖k‖ ^ n ≤ B := by
  obtain ⟨B,hB,hb⟩ := ha.bound n
  exact ⟨B,hB,fun j x k => (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg k) (le_add_of_nonneg_left zero_le_one) n)
    (norm_nonneg _)).trans (hb j x k)⟩

variable {d : ℕ} {V : PhaseBand} {r : Profile} (G : ChartModel d V r)

variable (C : Calculus (Op G.J G.L) (Modes G.J G.E G.L) (order d))
    (hC : ∀ Q ∈ C.ops, Represents G.θ (order d) Q (fun i => C.c i Q))

include hC in
theorem rapid : Rapid C := by
  intro Q hQ n
  choose B hB hb using fun i => ((hC Q hQ).nice i).raw_bound n
  exact ⟨B,hB,fun i _ => hb i⟩

include hC in
theorem energy_smooth (Q : Family (Op G.J G.L)) (hQ : Q ∈ C.ops) (j : G.J) :
    ContDiff ℝ ∞ (fun z : ℝ × G.E => energy C Q z.1 j z.2) := by
  unfold energy
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_fst.pow i).mul
    (Complex.reCLM.contDiff.comp (((((hC Q hQ).nice i).good 0).smooth j).comp contDiff_snd))

def model (rules : WeylRules C (G.H 0) G.charts.ω)
    (P : Family (Op G.J G.L)) (op : P ∈ C.ops) (sa : ∀ h, IsSelfAdjoint (P h))
    (first : C.c 0 P = principal (G.H 0) G.L) : Model G (F G.J G.L) where
  C := C
  rules := rules
  rapid := rapid G C hC
  P := P
  op := op
  sa := sa
  first := first
  e := vector G
  norm h i k := (vector_norm G h i k).le
  smooth Q hQ j := (energy_smooth G C hC Q hQ j).continuous
  weyl := by
    intro Q hQ hsa
    have hp := hC Q hQ
    obtain ⟨B,hB,hb⟩ := hp.column_bound C (fun _ => rfl) (hp.real hsa)
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with h hh
    intro _ i
    dsimp only
    rw [vector_zero]
    exact hh i.1 i.2.val

end BerryTabor.Toroidal.RapidModes
