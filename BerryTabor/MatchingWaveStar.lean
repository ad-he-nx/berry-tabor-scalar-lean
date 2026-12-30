module

public import BerryTabor.ConcentrationWave
public import BerryTabor.MatchingWaveUnique
public import BerryTabor.Remainder

@[expose] public section


/-!
# Adjoint symmetry and the real diagonal coefficient

Taking the adjoint reverses each shift. The symbol of a self-adjoint
family is fixed by this operation by uniqueness of the expansion.
-/

noncomputable section

namespace BerryTabor.Toroidal

open Symbol
open scoped ComplexConjugate

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
    {L : Submodule ℤ E} {K : ℕ} {a : Modes J E L}
    {p : ℕ → Modes J E L} {Q : Family (Op J L)}

theorem quant_star (θ : ℝ → J → E) (h : ℝ) (ha : Nice a) :
    star (quant θ h a) = quant θ h (adj a) := by
  erw [quant,tsum_star,← (Equiv.neg L).tsum_eq,quant]
  refine tsum_congr fun k => ?_
  change star (wave θ h (-k) (mode a (-k))) = _
  rw [wave_star θ h (-k) (ha.good (-k)).bounded,neg_neg]
  rfl

theorem expand_star (θ : ℝ → J → E) (K : ℕ) (hp : ∀ i, Nice (p i)) :
    star (expand θ K p) = expand θ K (fun i => adj (p i)) := by
  funext h
  erw [Pi.star_apply,expand,expand,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (quant θ h (p i)),star_smul,quant_star θ h (hp i),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (h^i) (quant θ h (adj (p i)))]
  simp

variable {θ : ℝ → J → E}

theorem Represents.star (hp : Represents θ K Q p) :
    Represents θ K (star Q) (fun i => adj (p i)) where
  nice i := (hp.nice i).adj
  trunc i hi := by
    funext j x k
    simp [adj,hp.trunc i hi]
  error := by
    have hh := hp.error.star
    have he : Star.star (Q - expand θ K p) = Star.star Q - Star.star (expand θ K p) := by
      funext h
      exact star_sub (Q h) (expand θ K p h)
    rw [he,expand_star θ K hp.nice] at hh
    exact hh

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

theorem Represents.hermitian (hp : Represents θ K Q p) (h : ∀ t, IsSelfAdjoint (Q t))
    (i : ℕ) : adj (p i) = p i := by
  have he : Star.star Q = Q := funext fun t => h t
  have hr := hp.star
  rw [he] at hr
  exact congrFun (hr.unique hp) i

theorem Represents.real (hp : Represents θ K Q p) (h : ∀ t, IsSelfAdjoint (Q t))
    (i : ℕ) (j : J) (x : E) : (p i j x 0).im = 0 := by
  have he := congrArg Complex.im (congrFun (congrFun (congrFun (hp.hermitian h i) j) x) 0)
  simp only [adj,neg_zero,Complex.conj_im] at he
  exact neg_eq_self.mp he

end BerryTabor.Toroidal
