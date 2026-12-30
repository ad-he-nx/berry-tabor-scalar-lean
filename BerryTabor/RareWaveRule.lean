module

public import BerryTabor.RareWaveLocal
public import BerryTabor.JetBase

@[expose] public section


/-!
# Scalar lower symbols from local toroidal coefficients

A fixed linear action-coordinate system sends the real part of each
diagonal mode to a smooth germ-local rule on action space. Equality with
a given operator expansion only requires agreement of the physical and
extended principal symbols in a neighborhood of the evaluation point.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BerryTabor.Toroidal
open Symbol
open Rare.Box (Point)

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {d : ℕ} {p : Background J E → J → E → ℝ}

/-- The values assigned to the other chart labels do not matter because
the output at j only uses the germ of the input on that same chart. -/
def Local.rule (hp : Local p) (e : E ≃L[ℝ] Point d) (j : J) : Jet.Rule d where
  R f _ x := p (fun _ => f ∘ e) j (e.symm x)
  germ := by
    intro f g x he _
    apply hp.germ
    exact he.comp_tendsto (by simpa using e.continuous.tendsto (e.symm x))
  family := by
    intro Z Y _ _ _ f _ b hf _ hb
    let H : Z → Y → Background J E := fun z y _ x => f z (y,e x)
    have hH (k : J) : Cube.Family (fun z (r : Y × E) => H z r.1 k r.2) :=
      hf.comp (Cube.Family.constant (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
    exact (hp.family hH j).comp ((Cube.Family.constant contDiff_id).prodMk
      ((Cube.Family.constant e.symm.contDiff).comp hb))

theorem Local.rule_eq (hp : Local p) (e : E ≃L[ℝ] Point d) (j : J)
    {A : Background J E} {f : Point d → ℝ} {x : E} (he : A j =ᶠ[𝓝 x] f ∘ e) (h : ℝ) :
    (hp.rule e j).R f h (e x) = p A j x := by
  simp only [rule,e.symm_apply_apply]
  exact hp.germ he.symm

variable (e : E ≃L[ℝ] Point d) (K : ℕ)
    (a : ℕ → Background J E → Modes J E L)
    (ha : ∀ i ∈ Finset.Ico 1 K, LocalModes (a i))

/-- The order-zero input is treated directly by Jet.Rule.symbol. -/
def diagonalRule (j : J) : Jet.Rule d where
  R f h x := ∑ i ∈ Finset.Ico 1 K, h^(i-1) * (a i (fun _ => f ∘ e) j (e.symm x) 0).re
  germ := by
    intro f g x he h
    refine Finset.sum_congr rfl fun i hi => ?_
    exact congrArg (h^(i-1) * ·) ((((ha i hi 0).comp Complex.reCLM.contDiff).rule e j).germ he h)
  family := by
    intro Z Y _ _ _ f t b hf ht hb
    refine Cube.Family.sum (Finset.Ico 1 K) (u := fun i z y =>
      (t z y)^(i-1) * (a i (fun _ x => f z (y,e x)) j (e.symm (b z y)) 0).re) ?_
    intro i hi
    have hu := (Cube.Family.constant (u := fun t : ℝ => t^(i-1)) (by fun_prop)).comp ht
    exact hu.mul ((((ha i hi 0).comp Complex.reCLM.contDiff).rule e j).family hf ht hb)

theorem diagonalRule_eq (j : J) {A : Background J E} {f : Point d → ℝ} {x : E}
    (he : A j =ᶠ[𝓝 x] f ∘ e) (h : ℝ) :
    (diagonalRule e K a ha j).symbol f h (e x) =
      A j x + ∑ i ∈ Finset.Ico 1 K, h^i * (a i A j x 0).re := by
  change f (e x) + h * (∑ i ∈ Finset.Ico 1 K,
    h^(i-1) * (a i (fun _ => f ∘ e) j (e.symm (e x)) 0).re) = _
  rw [Finset.mul_sum,e.symm_apply_apply,show f (e x) = A j x from he.eq_of_nhds.symm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := (Finset.mem_Ico.mp hi).1
  have he' : a i (fun _ => f ∘ e) j x 0 = a i A j x 0 := (ha i hi 0).germ he.symm
  rw [he',← mul_assoc,← pow_succ',Nat.sub_add_cancel hi']

theorem diagonalRule_energy {B : Type} [NormedRing B] [NormedAlgebra ℝ B]
    (C : Calculus B (Modes J E L) K) (Q : Family B)
    (j : J) {A : Background J E} {f : Point d → ℝ} {x : E}
    (he : A j =ᶠ[𝓝 x] f ∘ e) (hK : 0 < K)
    (h₀ : C.c 0 Q = principal A L)
    (hc : ∀ i ∈ Finset.Ico 1 K, C.c i Q j x 0 = a i A j x 0) (h : ℝ) :
    (diagonalRule e K a ha j).symbol f h (e x) = energy C Q h j x := by
  rw [diagonalRule_eq e K a ha j he,energy_formula C hK h₀]
  exact congrArg (A j x + ·) (Finset.sum_congr rfl fun i hi => by rw [hc i hi])

end BerryTabor.Toroidal
