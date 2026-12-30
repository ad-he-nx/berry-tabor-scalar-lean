module

public import BerryTabor.ConcentrationRapidRep
public import BerryTabor.RareRapid

@[expose] public section


/-!
# Adjoint symmetry and the real diagonal coefficient

Taking the adjoint reverses each shift. The symbol of a self-adjoint
family is fixed by this operation by uniqueness of the expansion.
-/

noncomputable section

namespace BerryTabor.Toroidal.RapidModes

open Symbol
open scoped ComplexConjugate

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] {K : ℕ} {a : Modes J E L}
    {p : ℕ → Modes J E L} {Q : Family (Op J L)}

theorem expand_star (θ : ℝ → J → E) (K : ℕ) (hp : ∀ i, RapidModes (p i)) :
    star (expand θ K p) = expand θ K (fun i => Toroidal.adj (p i)) := by
  funext h
  erw [Pi.star_apply,expand,expand,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (quant θ h (p i)),star_smul,quant_star θ h (hp i),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (quant θ h (Toroidal.adj (p i)))]
  simp

variable {θ : ℝ → J → E}

theorem Represents.star (hp : Represents θ K Q p) :
    Represents θ K (star Q) (fun i => Toroidal.adj (p i)) where
  nice i := (hp.nice i).adj
  uniform i := (hp.uniform i).adj
  trunc i hi := by
    funext j x k
    simp [Toroidal.adj,hp.trunc i hi]
  error := by
    have hh := hp.error.star
    have he : Star.star (Q - expand θ K p) = Star.star Q - Star.star (expand θ K p) := by
      funext h
      exact star_sub (Q h) (expand θ K p h)
    rw [he,expand_star θ K hp.nice] at hh
    exact hh

variable [IsZLattice ℝ L]

theorem Represents.hermitian (hp : Represents θ K Q p) (h : ∀ t, IsSelfAdjoint (Q t))
    (i : ℕ) : Toroidal.adj (p i) = p i := by
  have he : Star.star Q = Q := funext fun t => h t
  have hr := hp.star
  rw [he] at hr
  exact congrFun (hr.unique hp) i

theorem Represents.real (hp : Represents θ K Q p) (h : ∀ t, IsSelfAdjoint (Q t))
    (i : ℕ) (j : J) (x : E) : (p i j x 0).im = 0 := by
  have he := congrArg Complex.im (congrFun (congrFun (congrFun (hp.hermitian h i) j) x) 0)
  simp only [Toroidal.adj,neg_zero,Complex.conj_im] at he
  exact neg_eq_self.mp he

end BerryTabor.Toroidal.RapidModes

